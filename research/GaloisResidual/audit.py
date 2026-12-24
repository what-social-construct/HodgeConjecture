"""Emit the residual proof-dependency audit for `lake env lean --stdin`.

The two projects share the HodgeConjecture namespace. Module names locate
their sources and identify the origin of the imported product equivalence.
Private imports expose project theorem bodies to the existing Lean traversal.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
HODGE = HERE.parents[1]
ROOTS = {
    "GaloisResidual": HERE,
    "HodgeConjecture": HODGE,
    "GaloisObstructionTheory": HODGE.parent / "galois-obstruction-theory",
}
sys.dont_write_bytecode = True
sys.path.insert(0, str(HODGE / "scripts"))
from update_finite_point_audit_imports import header_imports


# All names in this table are relative to HodgeConjecture.
SPLIT = "finiteSeparableCollisionProductEquiv"
ANTI = "QuadricResidualSupport.anti_formula"
CHOW = "QuadricResidualProbe.chow"
REALIZATION = "ProjectiveLineProductChowFiberRealization.ordinaryChowCycleClass"

# Explicitly exclude alternative presentations of ambient H² spanning.
# The one-chart H² and overlap H¹ calculations are allowed.
FORBIDDEN = (
    "ProjectiveLineProductBetti.classes_span_of_coordinateProbe_injective",
    "ProjectiveLineProductBetti.classes_span_of_mayer_vietoris",
    "ProjectiveLineProductBetti.classes_span_of_local_cover",
    "ProjectiveLineProductAlmostSpanning.classes_span_of_overlapH1_generated",
    "ProjectiveLineProductSpanning.classes_span",
    "ProjectiveLineProductSpanning.coordinateSection_surjective",
    "ProjectiveLineProductSpanning.coordinateProbe_injective",
    "ProjectiveLineProductSpanning.coordinateEquiv",
    "ProjectiveLineProductGraph.test_eq",
    "ProjectiveLineProductGraph.graph_tests_injective",
    "ProjectiveLineProductGraph.diagonal_kernel_iff",
    "ProjectiveLineProductChowFiberRealization.fiberBettiRealization_surjective",
    "ProjectiveLineProductChowFiberRealization.ordinaryChowCycleClass_surjective",
    "ProjectiveLineProductChowFiberRealization.ordinaryChowBettiEquiv",
)

# Each entry gives the endpoint, required dependencies and extra exclusions.
CHECKS = (
    (ANTI, ("QuadricResidualSupport.anti_chart_zero",
            "ProjectiveLineProductAffineChartH2.chartH2_generated",
            "ProjectiveLineProductSpanning.overlapH1_generated"), (REALIZATION,)),
    (CHOW, (ANTI, "QuadricResidualProbe.conjugation_swap", REALIZATION), ()),
    ("GaloisResidual.residual_idempotent", (SPLIT, "GaloisResidual.residualUnit"),
     (ANTI, REALIZATION)),
    ("GaloisResidual.graph_residual",
     (SPLIT, "GaloisResidual.residualUnit", "QuadricResidualProbe.conjugation_swap"),
     (ANTI, REALIZATION, "ProjectiveLineProductSpanning.overlapH1_generated")),
    ("GaloisResidual.residual_chow", (SPLIT, CHOW, ANTI, REALIZATION), ()),
    ("GaloisResidual.residual_generation",
     (SPLIT, "GaloisResidual.cubic_iff", "GaloisResidual.quadratic_iff"),
     (ANTI, REALIZATION)),
    ("GaloisResidual.sign_algebraic",
     (ANTI, "ResidualExclusion.realization_iff", "GaloisResidual.graph_exclusion",
      "ProjectiveLineProductGraph.signed_test"), (CHOW,)),
    ("SplitResidualProbes.residual_eq_span",
     ("SplitResidualProbes.edge_reconstruction",), (SPLIT, ANTI, REALIZATION)),
)


def private_imports() -> list[str]:
    seen: set[str] = set()

    def visit(name: str) -> None:
        root = ROOTS.get(name.partition(".")[0])
        if root is None or name in seen:
            return
        seen.add(name)
        file = root.joinpath(*name.split(".")).with_suffix(".lean")
        for dep in header_imports(file.read_text(encoding="utf-8")):
            visit(dep)

    visit("HodgeConjecture.MathlibCompat.DeclarationDependencies")
    visit("HodgeConjecture.Realization.Betti.QuadricResidualProbe")
    for path in sorted((HERE / "GaloisResidual").rglob("*.lean")):
        visit(".".join(path.relative_to(HERE).with_suffix("").parts))
    if (HERE / "GaloisResidual.lean").exists():
        visit("GaloisResidual")
    return sorted(seen)


def lean_name(name: str) -> str:
    return "`HodgeConjecture." + name


def lean_list(names: tuple[str, ...]) -> str:
    return "[" + ", ".join(map(lean_name, names)) + "]"


def main() -> None:
    imports = private_imports()
    checks = ",\n    ".join(
        f"({lean_name(endpoint)}, {lean_list(required)}, {lean_list(excluded)})"
        for endpoint, required, excluded in CHECKS
    )
    print("module")
    for module in imports:
        print(f"import all {module}")
    print(f"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for imported in env.header.modules do
    if [`HodgeConjecture, `GaloisObstructionTheory, `GaloisResidual].any
        (fun root ↦ root.isPrefixOf imported.module) then
      unless imported.importAll && imported.hasData do
        throwError "Private bodies unavailable for {{imported.module}}"
      count := count + 1
  unless count == {len(imports)} do
    throwError "Expected {len(imports)} project modules, found {{count}}"
  let some idx := env.getModuleIdxFor? {lean_name(SPLIT)}
    | throwError "Missing imported collision product equivalence"
  let source := env.header.modules[idx]!.module
  unless source == `GaloisObstructionTheory.Hodge.Collision.FiniteSeparableDecomposition do
    throwError "Unexpected origin for the collision product equivalence {{source}}"
  logInfo m!"PASS private imports for {{count}} project modules and origin {{source}}"
  let forbidden : List Name := {lean_list(FORBIDDEN)}
  let checks : List (Name × List Name × List Name) := [
    {checks}]
  for (endpoint, required, excluded) in checks do
    unless (env.find? endpoint).isSome do
      throwError "Missing endpoint {{endpoint}}"
    let deps := HodgeConjecture.Research.declarationDependencies env endpoint
    for dependency in required do
      unless deps.contains dependency do
        throwError "{{endpoint}} must depend on {{dependency}}"
    for dependency in forbidden ++ excluded do
      if deps.contains dependency then
        throwError "{{endpoint}} unexpectedly depends on {{dependency}}"
    logInfo m!"PASS proof dependencies of {{endpoint}}"
""")


if __name__ == "__main__":
    main()
