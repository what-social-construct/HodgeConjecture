#!/usr/bin/env bash
# Run in a trusted Linux checkout with elan, git, Python 3 and a persistent build disk.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
pin=f56a316ddf7a930906d88b78d6f9a2668cffd0cf
mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
target=StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SeparablyClosedFieldInvariance
base=${XDG_CACHE_HOME:-$HOME/.cache}/hodge-field-invariance
stacks=${STACKS_DIR:-$base/$pin}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}

check_sources() {
  test "$(git -C "$stacks" rev-parse HEAD)" = "$pin" || { echo "Wrong Stacks revision" >&2; exit 1; }
  test -z "$(git -C "$stacks" status --porcelain --untracked-files=normal)" ||
    { echo "Use a clean pinned Stacks checkout" >&2; exit 1; }
  [[ $(cat lean-toolchain) == leanprover/lean4:v4.35.0 ]] || { echo "Wrong Lean pin" >&2; exit 1; }
  cmp lean-toolchain "$stacks/lean-toolchain"
  python3 - "$stacks" "$mathlib" <<'PY'
import json
import sys
from pathlib import Path
for directory in (Path.cwd(), Path(sys.argv[1])):
    packages = json.loads((directory / 'lake-manifest.json').read_text())['packages']
    pins = [p['rev'] for p in packages if p['name'] == 'mathlib']
    if pins != [sys.argv[2]]:
        sys.exit(f'Wrong Mathlib pin at {directory}')
PY
  echo "Stacks $pin, Mathlib $mathlib, $(cat lean-toolchain)"
}

if [[ $# == 1 && ${1:-} == --check-pins ]]; then
  : "${STACKS_DIR:?Set STACKS_DIR for the offline check}"
  check_sources
  exit
fi
[[ $# == 0 && $(uname -s) == Linux ]] ||
  { echo "Use Linux for the full run, or pass --check-pins with STACKS_DIR set" >&2; exit 2; }
mkdir -p "$base"
exec 9>"$base/runner.lock"
flock -n 9 || { echo "Another verification is running" >&2; exit 1; }
if [[ ! -e "$stacks" ]]; then
  git init -q "$stacks"
  git -C "$stacks" fetch --depth 1 https://github.com/AxiomMath/Stacks.git "$pin"
  git -C "$stacks" checkout --detach "$pin"
fi
stacks=$(cd "$stacks" && pwd)
check_sources
logs="$root/.lake/field-invariance/$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$logs"
echo "Saving verification in $logs"
exec > >(tee "$logs/run.log") 2>&1
git rev-parse HEAD
git status --short
sha256sum research/optional/*.lean
lean --version
df -h "$root" "$stacks"

# Keep both .lake directories between runs. Lake checks the build traces.
lake --no-cache exe cache get
lake --no-cache build HodgeConjecture.Realization.Etale.FieldPullExact \
  HodgeConjecture.Realization.Etale.PlaneInjection
(
  cd "$stacks"
  lake --no-cache exe cache get
  lake --no-cache build "$target" \
    StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow \
    StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
)
check_sources
path=$(lake --no-cache env printenv LEAN_PATH)
stack_path=$(cd "$stacks" && lake --no-cache env printenv LEAN_PATH)
export LEAN_PATH="$logs:$path:$stack_path"
lean -R research/optional -o "$logs/FieldInvariance.olean" research/optional/FieldInvariance.lean
lean -R research/optional research/optional/VerifyFieldInvariance.lean | tee "$logs/axioms.log"
grep -F 'PASS HodgeConjecture.Research.FieldInvariance.kummer_bijective ' "$logs/axioms.log"
