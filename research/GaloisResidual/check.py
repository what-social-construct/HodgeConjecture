"""Check the local two-project build, declaration inventory and proof dependencies."""
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import audit

ROOT = Path(__file__).resolve().parent
HODGE = ROOT.parents[1]
GALOIS = HODGE.parent / "galois-obstruction-theory"
REV = "bacc9435aef78f99a1a4eb1ddfed3e43c29dbb31"
LOCAL = [
    "Realization/Betti/QuadricResidualSupport",
    "Realization/Betti/QuadricResidualProbe",
    "Realization/Betti/QuadricResidualPairs",
    "Realization/Chow/Examples/SplitResidualProbes",
]


def preflight() -> None:
    if not (GALOIS / "GaloisObstructionTheory").is_dir():
        sys.exit(f"Expected local Galois checkout at {GALOIS}")
    for filename in ("lean-toolchain", "lake-manifest.json"):
        if (GALOIS / filename).read_bytes() != (HODGE / filename).read_bytes():
            sys.exit(f"The two project roots disagree on {filename}")
    # Verify the imported sources against the recorded revision. Allow independent
    # work in the Galois manuscript or in unrelated parts of its Lean library.
    modules = audit.private_imports()
    paths = [name.replace(".", "/") + ".lean" for name in modules
             if name.startswith("GaloisObstructionTheory.")]
    assert paths
    subprocess.run(["git", "diff", "--exit-code", "--stat", REV, "--",
                    "lakefile.lean", "lake-manifest.json", "lean-toolchain", *paths],
                   cwd=GALOIS, check=True)
    print(f"PASS {len(paths)} Galois module sources at {REV}", flush=True)


def declarations() -> list[str]:
    files = [HODGE / "HodgeConjecture" / (n + ".lean") for n in LOCAL]
    files.extend(sorted((ROOT / "GaloisResidual").glob("*.lean")))
    names = []
    for file in files:
        text = file.read_text()
        namespace, = re.findall(r"^namespace (\S+)", text, re.M)
        public = re.findall(r"^(?:@\[[^\]]*\] )?(?:def|theorem|abbrev|lemma) ([\w.]+)",
                            text, re.M)
        assert public, file
        names.extend(namespace + "." + name for name in public)
    assert len(names) == len(set(names))
    return sorted(names)


def verify() -> None:
    names = declarations()
    inventory = (ROOT / "declarations.txt").read_text().splitlines()
    if names != inventory:
        sys.exit("Public names differ from declarations.txt. Review the changes before updating it.")
    from io import StringIO
    from contextlib import redirect_stdout
    with redirect_stdout(StringIO()) as out:
        audit.main()
    body = out.getvalue().replace("module\n", "module\nimport Lean.Util.CollectAxioms\n", 1)
    entries = ",\n    ".join(chr(96) + name for name in names)
    body += """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let inventory : List Name := [
    """ + entries + """]
  for name in inventory do
    unless (env.find? name).isSome do
      throwError "Missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms.toList do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"PASS standard axiom boundary on {inventory.length} named declarations"
"""
    subprocess.run(["lake", "--no-cache", "env", "lean", "--stdin"],
                   cwd=ROOT, check=True, input=body, text=True)


if __name__ == "__main__":
    preflight()
    subprocess.run(["lake", "--no-cache", "build", "GaloisResidual",
                    "HodgeConjecture.MathlibCompat.DeclarationDependencies"],
                   cwd=ROOT, check=True)
    if "--build-only" not in sys.argv:
        verify()
