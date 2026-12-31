#!/usr/bin/env bash
# Run in a trusted source checkout. Never disable Comparator's sandbox.
set -euo pipefail
check_only=false
if [[ ${1:-} == --check-inputs ]]; then
  check_only=true
  shift
fi
[[ $# == 1 ]] || { echo "Usage: $0 [--check-inputs] CANDIDATE_DIR" >&2; exit 2; }
cd "$1"
for file in Challenge.lean Solution.lean HodgeConjecture.lean Verify.lean \
    HodgeConjecture/Realization/GeometricHodgeStatement.lean; do
  test -s "$file" || { echo "Missing $file" >&2; exit 1; }
done
python3 - <<'PY'
import json
from pathlib import Path
def require(ok, message):
    if not ok:
        raise SystemExit(message)
require(Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0', 'Wrong Lean pin')
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
require([p['rev'] for p in packages if p['name'] == 'mathlib'] ==
        ['56a005855ea17e0b0958f73ec801ae140b0a1679'], 'Wrong Mathlib pin')
config = json.loads(Path('comparator.json').read_text())
require(config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
        and config['theorem_names'] == ['HodgeConjecture.Specialization.descent']
        and not config.get('definition_names')
        and set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'},
        'Unexpected Comparator configuration')
print('PASS candidate inputs and pins')
PY
if [[ $check_only == true ]]; then exit 0; fi
[[ $(uname -s) == Linux ]] || { echo "Linux is required for replay" >&2; exit 2; }
command -v bwrap >/dev/null || { echo "Install Bubblewrap" >&2; exit 2; }
bwrap --ro-bind / / --unshare-net -- /bin/true
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
logs="$PWD/.lake/submission/$(date -u +%Y%m%dT%H%M%SZ)-$$"
mkdir -p "$logs"
echo "Saving verification in $logs"
exec > >(tee "$logs/run.log") 2>&1
sha256sum *.lean lean-toolchain lake-manifest.json comparator.json
find HodgeConjecture -name '*.lean' -type f -print0 | sort -z | xargs -0 sha256sum > "$logs/sources.sha256"
lean --version
lake --no-cache exe cache get
lake --no-cache build
lake --no-cache env lean Verify.lean | tee "$logs/axioms.log"
grep -F 'PASS HodgeConjecture.GeometricHodge.statement_of_specialization ' "$logs/axioms.log"
lake comparator --paranoid 2>&1 | tee "$logs/comparator.log"
