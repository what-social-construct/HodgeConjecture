#!/usr/bin/env python3
"""Refresh the generic HodgeH exports from the pinned Galois handoff.

This script transforms import paths and namespaces only. It neither runs Lean
nor asserts that generated declarations have been checked. Source fixes against
the original handoff are recorded verbatim in source-patches.diff.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess

SOURCE_URL = "https://github.com/what-social-construct/galois-obstruction-theory"
SOURCE_PIN = "2563b3854cf5b97b69be9619be5431564057ded1"
GRH_URL = "https://github.com/lsernau/grh-lean.git"
GRH_PIN = "72fead102f663d5c7a407964a13dc0cf9d977207"
MATHLIB_PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0\n"
SOURCE_NAMESPACE = "HodgeConjecture.HodgeDiagonal"
EXPORT_NAMESPACE = "HodgeConjecture.HodgeAdapters"
VERIFICATION_SOURCE_NAMESPACE = "HodgeHandoffVerification"
VERIFICATION_EXPORT_NAMESPACE = "HodgeHAdapters.Verification"
SOURCE_FILES = {
    "GaloisObstructionTheory/Hodge/Realization/Hodge/SquareZeroPoints.lean":
        "HodgeHAdapters/SquareZeroPoints.lean",
    "GaloisObstructionTheory/Hodge/Realization/Hodge/EmptySymbol.lean":
        "HodgeHAdapters/EmptySymbol.lean",
    "research/HodgeDiagonal/HodgeDiagonal/Evaluation.lean":
        "HodgeHAdapters/Evaluation.lean",
    "research/HodgeDiagonal/HodgeDiagonal/AffineEvaluation.lean":
        "HodgeHAdapters/AffineEvaluation.lean",
    "research/HodgeDiagonal/HodgeDiagonal/RelativeEvaluation.lean":
        "HodgeHAdapters/RelativeEvaluation.lean",
    "research/HodgeDiagonal/HodgeDiagonal/NormalizedSymbol.lean":
        "HodgeHAdapters/NormalizedSymbol.lean",
}
IMPORT_RENAMES = {
    "GaloisObstructionTheory.Hodge.Realization.Hodge.EmptySymbol": "HodgeHAdapters.EmptySymbol",
    "GaloisObstructionTheory.Hodge.Realization.Hodge.SquareZeroPoints": "HodgeHAdapters.SquareZeroPoints",
    "HodgeDiagonal.Evaluation": "HodgeHAdapters.Evaluation",
    "HodgeDiagonal.AffineEvaluation": "HodgeHAdapters.AffineEvaluation",
    "HodgeDiagonal.RelativeEvaluation": "HodgeHAdapters.RelativeEvaluation",
    "HodgeDiagonal.NormalizedSymbol": "HodgeHAdapters.NormalizedSymbol",
}
LAKEFILE = f'''name = "hodge-h-adapters"
version = "0.1.0"
defaultTargets = ["HodgeHAdapters"]

[[require]]
name = "GRH"
git = "{GRH_URL}"
rev = "{GRH_PIN}"
subDir = "grh"

[[lean_lib]]
name = "HodgeHAdapters"
'''
ROOT_MODULE = '''import HodgeHAdapters.AffineEvaluation
import HodgeHAdapters.RelativeEvaluation
import HodgeHAdapters.NormalizedSymbol

/-!
Generic degree-zero adapters for the actual upstream `New.Variety.HodgeH`.
The independent research package keeps the main HodgeConjecture library's
cohomology interfaces and dependency pins unchanged.
-/
'''


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def transform(text: str) -> str:
    for source, target in IMPORT_RENAMES.items():
        text = text.replace(source, target)
    text = text.replace(SOURCE_NAMESPACE, EXPORT_NAMESPACE)
    return text


def check_generic_dependencies(text: str, source_name: str) -> None:
    if re.search(r"(?m)^(?:public\s+)?import\s+.*\b(?:GaloisObstructionTheory|HodgeDiagonal)\.", text):
        raise SystemExit(f"Unconverted Galois or draft-package import in {source_name}")
    if SOURCE_NAMESPACE in text:
        raise SystemExit(f"Unconverted adapter namespace in {source_name}")


def original(repo: Path, name: str) -> bytes:
    return subprocess.check_output(
        ["git", "-C", str(repo), "show", f"{SOURCE_PIN}:{name}"]
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", required=True, type=Path,
                        help="Galois source tree, including any checked source fixes")
    parser.add_argument("--baseline-repo", type=Path,
                        help="Local Galois git repository containing the original pinned commit; defaults to --source")
    parser.add_argument("--verification-source", type=Path,
                        help="Optional original-namespace handoff verification file to snapshot")
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    source = args.source.resolve()
    baseline_repo = (args.baseline_repo or source).resolve()
    output = args.output.resolve()
    source_contents = {name: (source / name).read_bytes() for name in SOURCE_FILES}
    baseline_contents = {name: original(baseline_repo, name) for name in SOURCE_FILES}
    manifest_path = "research/HodgeDiagonal/lake-manifest.json"
    manifest_source = (source / manifest_path).read_bytes()
    manifest_baseline = original(baseline_repo, manifest_path)
    if manifest_source != manifest_baseline:
        raise SystemExit("Refusing a modified source manifest; retain the exact frozen dependency pins")
    manifest = json.loads(manifest_source)
    packages = manifest["packages"]
    removed = [p for p in packages if p["name"] in
               ("galois-obstruction-theory", "«galois-obstruction-theory»")]
    if len(removed) != 1 or removed[0]["type"] != "path":
        raise SystemExit("Expected exactly one Galois path dependency in source manifest")
    manifest["packages"] = [p for p in packages if p not in removed]
    if any(p["type"] != "git" for p in manifest["packages"]):
        raise SystemExit("Standalone exports must have no remaining path dependencies")
    by_name = {p["name"]: p for p in manifest["packages"]}
    if by_name["GRH"]["rev"] != GRH_PIN or by_name["GRH"]["subDir"] != "grh":
        raise SystemExit("Unexpected GRH pin or subdirectory")
    if by_name["mathlib"]["rev"] != MATHLIB_PIN:
        raise SystemExit("Unexpected Mathlib pin")
    manifest["name"] = "«hodge-h-adapters»"
    if (source / "research/HodgeDiagonal/lean-toolchain").read_text() != TOOLCHAIN:
        raise SystemExit("Unexpected source Lean toolchain")
    template_path = Path(__file__).resolve().with_name("verification-template.lean")
    verification_source = args.verification_source or template_path
    verification_bytes = verification_source.read_bytes()
    verification = transform(verification_bytes.decode()).replace(
        VERIFICATION_SOURCE_NAMESPACE, VERIFICATION_EXPORT_NAMESPACE)
    check_generic_dependencies(verification, str(verification_source))
    artifacts = {}
    patches = []
    files = {}
    for name, destination in SOURCE_FILES.items():
        baseline = baseline_contents[name]
        current = source_contents[name]
        exported_text = transform(current.decode())
        check_generic_dependencies(exported_text, name)
        exported = exported_text.encode()
        artifacts[destination] = exported
        files[destination] = {
            "sourcePath": name,
            "pinnedSourceSha256": sha256(baseline),
            "workingSourceSha256": sha256(current),
            "exportSha256": sha256(exported),
            "sourceChangedFromPin": baseline != current,
        }
        patches.extend(difflib.unified_diff(
            baseline.decode().splitlines(keepends=True),
            current.decode().splitlines(keepends=True),
            fromfile=f"a/{name}", tofile=f"b/{name}"))
    artifacts["HodgeHAdapters/Verification.lean"] = verification.encode()
    artifacts["HodgeHAdapters.lean"] = ROOT_MODULE.encode()
    artifacts["lakefile.toml"] = LAKEFILE.encode()
    artifacts["lake-manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    artifacts["lean-toolchain"] = TOOLCHAIN.encode()
    artifacts["source-patches.diff"] = "".join(patches).encode()
    artifacts["scripts/verification-template.lean"] = verification_bytes
    provenance = {
        "sourceRepository": SOURCE_URL,
        "sourceCommit": SOURCE_PIN,
        "sourceNamespace": SOURCE_NAMESPACE,
        "exportNamespace": EXPORT_NAMESPACE,
        "modulePrefix": "HodgeHAdapters",
        "generatorSha256": sha256(Path(__file__).read_bytes()),
        "transformations": {"imports": IMPORT_RENAMES,
                            "namespace": {SOURCE_NAMESPACE: EXPORT_NAMESPACE},
                            "verificationNamespace": {
                                VERIFICATION_SOURCE_NAMESPACE: VERIFICATION_EXPORT_NAMESPACE}},
        "dependencyPins": {"GRH": GRH_PIN, "mathlib": MATHLIB_PIN,
                           "Lean": TOOLCHAIN.strip()},
        "sourceManifestSha256": sha256(manifest_source),
        "files": files,
        "verificationSourceSha256": sha256(verification_bytes),
        "generatedArtifactsSha256": {name: sha256(data) for name, data in sorted(artifacts.items())},
        "verificationNote": "This generator does not run Lean. See the separate checked build record.",
    }
    artifacts["provenance.json"] = (json.dumps(provenance, indent=2) + "\n").encode()
    for name, data in artifacts.items():
        destination = output / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    print(f"Refreshed {len(SOURCE_FILES)} generic modules and the verification probe in {output}")
    print(f"Source fixes: {sum(f['sourceChangedFromPin'] for f in files.values())} files; see source-patches.diff")


if __name__ == "__main__":
    main()
