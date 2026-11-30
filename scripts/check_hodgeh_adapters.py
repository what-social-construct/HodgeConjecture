#!/usr/bin/env python3
"""Regenerate and compile the independent, frozen research/HodgeHAdapters package."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import threading
import time
import traceback

GALOIS_URL = "https://github.com/what-social-construct/galois-obstruction-theory.git"
GALOIS_REV = "2563b3854cf5b97b69be9619be5431564057ded1"
GRH_REV = "72fead102f663d5c7a407964a13dc0cf9d977207"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
PACKAGE = Path("research/HodgeHAdapters")
EXPORT_NAMESPACE = "HodgeConjecture.HodgeAdapters"
GENERIC_TARGETS = (
    "HodgeHAdapters.EmptySymbol", "HodgeHAdapters.SquareZeroPoints",
    "HodgeHAdapters.Evaluation", "HodgeHAdapters.AffineEvaluation",
    "HodgeHAdapters.RelativeEvaluation", "HodgeHAdapters.NormalizedSymbol",
)
GRH_ROOTS = (
    "Lib.Cohomology.Hodge.Site",
    "Lib.Cohomology.Etale.RelativeChains",
    "Lib.Cohomology.Hodge.DiagonalClass",
)
AUDITED_DECLARATIONS = {
    f"{EXPORT_NAMESPACE}.{name}" for name in (
        "affineTestPoint_bijective", "affineHodgeZeroEquiv", "evaluate_affine",
        "affineHodgeZeroEquiv_natural", "relativeHodgeZeroEquivKer",
        "relativeHodgeZeroEquivKer_val", "representedRelativeHodgeZeroEquivKer",
        "representedRelativeHodgeZeroEquivKer_val", "evaluateRelative_symbolClass_zero",
        "evaluateRelative_diagonal_eq_one",
    )
} | {"HodgeHAdapters.Verification.surjective_represented_complement_forget"}
PERMITTED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(args: list[str], cwd: Path) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def artifact_path(root: Path, relative: str) -> Path:
    path = root / relative
    if Path(relative).is_absolute() or ".." in Path(relative).parts:
        raise ValueError(f"Invalid generated artifact path: {relative}")
    return path


def compare_regenerated(package: Path, regenerated: Path) -> dict[str, str]:
    """Compare the full generated output and committed provenance byte for byte."""
    provenance = json.loads((package / "provenance.json").read_text())
    listed = provenance["generatedArtifactsSha256"]
    expected = set(listed) | {"provenance.json"}
    actual = {str(path.relative_to(regenerated)) for path in regenerated.rglob("*")
              if path.is_file()}
    if actual != expected:
        raise ValueError(f"Regenerated file set differs: missing={expected - actual}, "
                         f"extra={actual - expected}")
    hashes = {}
    for relative in sorted(expected):
        committed = artifact_path(package, relative)
        fresh = artifact_path(regenerated, relative)
        if committed.read_bytes() != fresh.read_bytes():
            raise ValueError(f"Regenerated artifact differs from committed bytes: {relative}")
        digest = sha256(committed)
        if relative != "provenance.json" and digest != listed[relative]:
            raise ValueError(f"Committed provenance hash is incorrect: {relative}")
        hashes[relative] = digest
    return hashes


def strip_comments(source: str) -> str:
    """Preserve lines while removing nested Lean block and line comments."""
    result: list[str] = []
    depth = 0
    position = 0
    while position < len(source):
        if source.startswith("/-", position):
            depth += 1
            result.extend("  ")
            position += 2
        elif depth and source.startswith("-/", position):
            depth -= 1
            result.extend("  ")
            position += 2
        elif not depth and source.startswith("--", position):
            end = source.find("\n", position)
            if end == -1:
                break
            result.extend(" " * (end - position))
            position = end
        else:
            character = source[position]
            result.append(character if not depth or character == "\n" else " ")
            position += 1
    if depth:
        raise ValueError("Unterminated Lean block comment")
    return "".join(result)


def grh_build_order(source_root: Path) -> list[str]:
    """Topologically order actual GRH imports; fetch Mathlib from its cache."""
    ordered: list[str] = []
    completed: set[str] = set()
    active: set[str] = set()

    def visit(module: str) -> None:
        if module in completed:
            return
        if module in active:
            raise ValueError(f"Cyclic GRH imports at {module}")
        path = source_root / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            raise ValueError(f"Missing GRH module source: {module}")
        active.add(module)
        imports = re.findall(
            r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)",
            strip_comments(path.read_text()), re.MULTILINE,
        )
        for imported in (item for line in imports for item in line.split()):
            local = source_root / (imported.replace(".", "/") + ".lean")
            if local.is_file():
                visit(imported)
            elif imported.split(".")[0] in {"Lib", "New", "Main"}:
                raise ValueError(f"Missing local import {imported} in {module}")
        active.remove(module)
        completed.add(module)
        ordered.append(module)

    for root in GRH_ROOTS:
        visit(root)
    return ordered


def audited_names(output: str) -> list[str]:
    names = re.findall(
        r"PASS generic Hodge handoff axiom boundary:\s+([A-Za-z0-9_.]+)\s*;", output
    )
    if len(names) != 11 or set(names) != AUDITED_DECLARATIONS:
        raise ValueError(f"Expected eleven distinct completed handoff axiom audits; got {names}")
    return names


class Checker:
    def __init__(self, checkout: Path, work_dir: Path, log_dir: Path,
                 grh_cache_dir: Path | None = None):
        self.checkout = checkout
        self.package = checkout / PACKAGE
        self.work_dir = work_dir
        self.log_dir = log_dir
        self.grh_cache_dir = grh_cache_dir
        self.log_dir.mkdir(parents=True, exist_ok=True)
        self.summary: dict = {
            "status": "running", "verification_commit": os.environ.get("GITHUB_SHA"),
            "expected": {"galois_baseline": GALOIS_REV, "GRH": GRH_REV,
                         "mathlib": MATHLIB_REV, "toolchain": TOOLCHAIN},
            "permitted_axioms": PERMITTED_AXIOMS, "steps": [],
        }
        self.save()

    def save(self) -> None:
        (self.log_dir / "summary.json").write_text(
            json.dumps(self.summary, indent=2) + "\n"
        )

    def run(self, label: str, args: list[str], cwd: Path) -> Path:
        logfile = self.log_dir / f"{len(self.summary['steps']):02d}-{label}.log"
        started = time.monotonic()
        record = {"label": label, "command": args, "cwd": str(cwd),
                  "log": logfile.name, "status": "running"}
        self.summary["steps"].append(record)
        self.save()
        print(f"START {label}: {shlex.join(args)}", flush=True)
        with logfile.open("w") as output:
            output.write(f"$ {shlex.join(args)}\n")
            output.flush()
            process = subprocess.Popen(
                args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, bufsize=1,
            )

            def copy_output() -> None:
                assert process.stdout is not None
                for line in process.stdout:
                    output.write(line)
                    output.flush()
                    print(line, end="", flush=True)

            reader = threading.Thread(target=copy_output)
            reader.start()
            while True:
                try:
                    code = process.wait(timeout=60)
                    break
                except subprocess.TimeoutExpired:
                    print(f"RUNNING {label}: {time.monotonic() - started:.0f}s", flush=True)
            reader.join()
        record.update(returncode=code, seconds=round(time.monotonic() - started, 2),
                      status="passed" if code == 0 else "failed")
        self.save()
        print(f"FINISH {label}: exit {code} ({record['seconds']}s)", flush=True)
        if code:
            raise subprocess.CalledProcessError(code, args)
        return logfile

    def lake(self, label: str, *args: str) -> Path:
        # Running from the independent package selects its own lean-toolchain.
        return self.run(label, ["lake", "-d", str(self.package), *args], self.package)

    def build_adapters(self) -> None:
        dependencies = {
            "HodgeHAdapters.Evaluation": ("HodgeHAdapters.EmptySymbol",),
            "HodgeHAdapters.AffineEvaluation": (
                "HodgeHAdapters.Evaluation", "HodgeHAdapters.SquareZeroPoints"),
            "HodgeHAdapters.RelativeEvaluation": ("HodgeHAdapters.AffineEvaluation",),
            "HodgeHAdapters.NormalizedSymbol": ("HodgeHAdapters.Evaluation",),
        }
        unavailable: set[str] = set()
        first_failure: subprocess.CalledProcessError | None = None
        self.summary.update(adapter_failures=[], adapter_skipped=[])
        for module in GENERIC_TARGETS:
            missing = [name for name in dependencies.get(module, ()) if name in unavailable]
            if missing:
                unavailable.add(module)
                self.summary["adapter_skipped"].append({"module": module, "dependencies": missing})
                self.save()
                print(f"SKIP {module}: unavailable dependencies {missing}", flush=True)
                continue
            try:
                self.lake("adapter-" + module, "build", module)
            except subprocess.CalledProcessError as error:
                unavailable.add(module)
                if first_failure is None:
                    first_failure = error
                self.summary["adapter_failures"].append({
                    "module": module, "returncode": error.returncode,
                    "command": error.cmd, "log": self.summary["steps"][-1]["log"],
                })
                self.save()
        if first_failure is not None:
            # NormalizedSymbol is independent of AffineEvaluation/RelativeEvaluation.
            # Finish available adapter targets, retain the first error, and skip the audit.
            raise first_failure

    def check_clean(self, repository: Path, expected: str | None = None) -> str:
        actual = capture(["git", "rev-parse", "HEAD"], repository)
        if expected is not None and actual != expected:
            raise ValueError(f"Wrong HEAD in {repository}: {actual}; expected {expected}")
        changed = capture(["git", "status", "--porcelain", "--untracked-files=no"], repository)
        if changed:
            raise ValueError(f"Tracked source or manifest changed in {repository}:\n{changed}")
        return actual

    def regenerate(self) -> None:
        baseline = self.work_dir / "galois-baseline"
        baseline.mkdir()
        self.run("provenance-git-init", ["git", "init", "--quiet"], baseline)
        self.run("provenance-git-remote", ["git", "remote", "add", "origin", GALOIS_URL], baseline)
        self.run("provenance-git-fetch", ["git", "fetch", "--depth", "1", "origin", GALOIS_REV], baseline)
        self.run("provenance-git-checkout", ["git", "checkout", "--detach", "FETCH_HEAD"], baseline)
        self.check_clean(baseline, GALOIS_REV)
        patch = self.package / "source-patches.diff"
        if patch.read_bytes():
            self.run("source-patch-check", ["git", "apply", "--check", str(patch)], baseline)
            self.run("source-patch-apply", ["git", "apply", str(patch)], baseline)
        generated = self.work_dir / "regenerated"
        self.run("regenerate-exports", [
            sys.executable, str(self.package / "scripts/refresh_exports.py"),
            "--source", str(baseline), "--baseline-repo", str(baseline),
            "--verification-source", str(self.package / "scripts/verification-template.lean"),
            "--output", str(generated),
        ], self.package)
        hashes = compare_regenerated(self.package, generated)
        provenance = json.loads((self.package / "provenance.json").read_text())
        expected_pins = {"GRH": GRH_REV, "mathlib": MATHLIB_REV, "Lean": TOOLCHAIN}
        if (provenance["sourceCommit"] != GALOIS_REV or
                provenance["dependencyPins"] != expected_pins or
                provenance["exportNamespace"] != EXPORT_NAMESPACE or
                provenance["modulePrefix"] != "HodgeHAdapters"):
            raise ValueError("Unexpected export provenance pins or namespace")
        expected_exports = {module.replace(".", "/") + ".lean" for module in GENERIC_TARGETS}
        if set(provenance["files"]) != expected_exports:
            raise ValueError("Expected exactly the six generic exported source files")
        self.summary.update(regeneration="byte-identical", package_sha256=hashes,
                            generator_sha256=sha256(self.package / "scripts/refresh_exports.py"))
        self.save()
        (self.log_dir / "provenance.json").write_bytes((self.package / "provenance.json").read_bytes())
        print("PASS: every generated artifact and provenance match committed bytes", flush=True)

    def verify_dependencies(self) -> dict:
        self.check_clean(self.checkout, self.summary["verification_commit"])
        manifest = json.loads((self.package / "lake-manifest.json").read_text())
        packages_dir = self.package / manifest["packagesDir"]
        pinned = {item["name"]: item for item in manifest["packages"]}
        if any(item["type"] != "git" for item in pinned.values()):
            raise ValueError("The independent package must have no Galois/path dependency")
        for name, expected in (("GRH", GRH_REV), ("mathlib", MATHLIB_REV)):
            entry = pinned[name]
            if entry["rev"] != expected or entry["inputRev"] != expected:
                raise ValueError(f"Unexpected frozen manifest pin for {name}: {entry}")
        if pinned["GRH"].get("subDir") != "grh":
            raise ValueError("Unexpected GRH subdirectory")
        result = {}
        for item in manifest["packages"]:
            dependency = packages_dir / item["name"]
            self.check_clean(dependency, item["rev"])
            result[item["name"]] = {
                "rev": item["rev"], "inputRev": item.get("inputRev"),
                "url": item["url"], "subDir": item.get("subDir"),
            }
        self.summary["dependencies"] = result
        self.save()
        print("PINNED DEPENDENCIES " + json.dumps(result, sort_keys=True), flush=True)
        return pinned

    def check(self) -> None:
        if self.work_dir.exists():
            raise ValueError(f"Use a fresh work directory: {self.work_dir}")
        self.work_dir.mkdir(parents=True)
        self.summary["verification_commit"] = self.check_clean(
            self.checkout, os.environ.get("GITHUB_SHA")
        )
        self.save()
        self.regenerate()
        if (self.package / "lean-toolchain").read_text().strip() != TOOLCHAIN:
            raise ValueError("The independent package has an unexpected Lean toolchain")
        self.run("lean-toolchain", ["elan", "toolchain", "install", TOOLCHAIN], self.package)
        version_log = self.lake("lean-version", "env", "lean", "--version")
        if not re.search(r"version 4\.35\.0(?:[\s,)])", version_log.read_text()):
            raise ValueError("The compiler did not report the frozen Lean version 4.35.0")
        # Never run lake update. The package's committed manifest fixes all Git revisions.
        self.lake("mathlib-cache", "exe", "cache", "get")
        pinned = self.verify_dependencies()
        grh = self.package / ".lake/packages/GRH"
        grh_source = grh / pinned["GRH"]["subDir"] / "src"
        order = grh_build_order(grh_source)
        if len(order) != 28:
            raise ValueError(f"Unexpected GRH import closure: {len(order)} modules; expected 28")
        hashes = {}
        for module in order:
            path = grh_source / (module.replace(".", "/") + ".lean")
            hashes[f"GRH/{path.relative_to(grh)}"] = sha256(path)
        self.summary.update(grh_build_order=order, grh_source_sha256=hashes)
        self.save()
        print("PACKAGE SOURCE HASHES " + json.dumps(self.summary["package_sha256"], sort_keys=True), flush=True)
        print("GRH SOURCE HASHES " + json.dumps(hashes, sort_keys=True), flush=True)
        grh_build = grh / pinned["GRH"]["subDir"] / ".lake/build"
        if self.grh_cache_dir is not None and self.grh_cache_dir.is_dir():
            # Restore only after Lake has cloned and verified the pinned source tree.
            shutil.copytree(self.grh_cache_dir, grh_build, dirs_exist_ok=True)
            self.summary["grh_cache_restored"] = True
            self.save()
        # Complete each expensive full-Mathlib import before starting another.
        for module in order:
            self.lake("grh-" + module, "build", module)
        if self.grh_cache_dir is not None:
            self.check_clean(grh, GRH_REV)
            shutil.copytree(grh_build, self.grh_cache_dir, dirs_exist_ok=True)
            self.summary["grh_cache_ready"] = True
            self.save()
            output_path = os.environ.get("GITHUB_OUTPUT")
            if output_path:
                with Path(output_path).open("a") as output:
                    output.write("grh-cache-ready=true\n")
        self.build_adapters()
        self.lake("package", "build", "HodgeHAdapters")
        self.lake("verification-module", "build", "HodgeHAdapters.Verification")
        probe_log = self.lake("handoff-probe", "env", "lean", "HodgeHAdapters/Verification.lean")
        self.summary["axiom_boundary_declarations"] = audited_names(probe_log.read_text())
        self.verify_dependencies()
        # Recheck hashes after compilation, including manifests and verification source.
        compare_regenerated(self.package, self.work_dir / "regenerated")
        self.summary["status"] = "passed"
        self.save()
        print("PASS: regenerated pinned HodgeHAdapters package and eleven handoff axiom boundaries", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, default=Path.cwd())
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--log-dir", type=Path, required=True)
    parser.add_argument("--grh-cache-dir", type=Path,
                        help="Optional staging directory containing only GRH build artifacts")
    args = parser.parse_args()
    checker = Checker(args.checkout.resolve(), args.work_dir.resolve(), args.log_dir.resolve(),
                      args.grh_cache_dir.resolve() if args.grh_cache_dir else None)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    try:
        checker.check()
        return 0
    except Exception as error:
        checker.summary.update(status="failed", first_error=str(error))
        checker.save()
        traceback.print_exc()
        (checker.log_dir / "first-error.txt").write_text(traceback.format_exc())
        # Preserve the first build error; separately report a source integrity failure.
        if (checker.checkout / ".git").exists():
            try:
                checker.check_clean(checker.checkout, checker.summary["verification_commit"])
            except Exception as integrity_error:
                checker.summary["source_integrity_error"] = str(integrity_error)
                checker.save()
        return error.returncode if isinstance(error, subprocess.CalledProcessError) else 1


if __name__ == "__main__":
    sys.exit(main())
