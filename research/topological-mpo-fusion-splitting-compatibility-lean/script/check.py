"""Check the local source and evidence. Optionally point Lake at a verified Mathlib checkout."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output"
PIN = ROOT / "input/atlas/lean"
LOG = ROOT / "work/check"
MOD = "ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility"
MODULE = Path(*MOD.split("."))
TARGET = MOD + ".fusion_splitting_compatibility"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def read_json(file):
    return json.loads(file.read_text())


def check_hashes(manifest, root):
    items = set()
    for line in manifest.read_text().splitlines():
        sha, name = line.split("  ", 1)
        file = root / name
        require(file.is_file() and digest(file) == sha, f"Content differs from the record for {name}")
        items.add(file)
    return items


def check_source():
    inputs = check_hashes(ROOT / "input/SHA256", ROOT / "input")
    files = check_hashes(LOG / "source.sha256", ROOT)
    original = PIN / MODULE
    require((original / "Definition.lean").read_bytes() == (OUT / MODULE / "Definition.lean").read_bytes(),
            "The definitions differ.")
    require((PIN / "lean-toolchain").read_bytes() == (OUT / "lean-toolchain").read_bytes(),
            "The toolchain differs.")
    packages = read_json(OUT / "lake-manifest.json")["packages"]
    full = read_json(PIN / "lake-manifest.json")["packages"]
    require(packages == [p for p in full if p["name"] != "constructive_qft_comparator"],
            "Lake dependencies do not match the used Atlas lock.")
    with (OUT / "provenance/Lake.tsv").open() as f:
        rows = {r["name"]: r for r in csv.DictReader(f, delimiter="\t")}
    for p in packages:
        row = rows[p["name"]]
        require(row["revision"] == p["rev"] and row["url"] == p["url"]
                and digest(OUT / "license" / row["license_file"]) == row["license_sha256"],
                f"Dependency metadata mismatch for {p['name']}")
    header = "theorem fusion_splitting_compatibility "
    def statement(path):
        return path.read_text().split(header, 1)[1].split(" := by", 1)[0]
    require(statement(original / "Challenge.lean") == statement(OUT / "Solution.lean"),
            "The theorem header does not match the challenge verbatim.")
    seen = set()
    def visit(module):
        if module in seen or module.startswith("Mathlib."):
            return
        file = OUT.joinpath(*module.split(".")).with_suffix(".lean")
        require(file in files, f"Unexpected local import {module}")
        seen.add(module)
        for name in re.findall(r"^(?:public )?import (\S+)", file.read_text(), re.M):
            visit(name)
    visit("Solution")
    require(MOD + ".Definition" in seen and "Challenge" not in seen, "Unexpected Atlas dependency.")
    for file in files:
        if file.suffix == ".lean":
            require(not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", file.read_text()),
                    f"Review source marker in {file.name}")
    print(f"{len(inputs)} inputs and {len(files)} build/source/license files match their digests.")
    print(f"Exact statement header and definitions. {len(seen)} local modules including the definition.")
    return packages, rows


def check_report():
    cfg = read_json(OUT / "comparator.json")
    require(cfg["theorem_names"] == [TARGET] and set(cfg["permitted_axioms"]) == ALLOWED,
            "Review the Comparator target or permitted axioms.")
    for name, n in [("axiom", 25), ("supplement", 5)]:
        log = (LOG / f"{name}.log").read_text()
        ax = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log)
        require(len(ax) == n and all(set(re.split(r",\s*", s)) == ALLOWED for _, s in ax),
                f"Review {name}.log")
        if name == "axiom":
            require(TARGET in dict(ax), "Missing main axiom report.")
    for file, kernels in [("comparator", {"Lean default"}),
                          ("paranoid", {"Lean default", "Lean paranoid", "lean4lean",
                                        "nanoda", "con-ron", "con-leche"})]:
        data = read_json(LOG / f"{file}.json")
        report = data["report"]
        require(data["judgement"] == "accepted" and data["sandboxed"] is False,
                f"Review local {file} verdict.")
        require(all(report["config"][k] == v for k, v in cfg.items()), "Configuration mismatch.")
        for step in ("resolve_dependencies", "build_challenge", "build_solution",
                     "export_challenge", "export_solution", "compare_statements", "check_axioms"):
            require(report[step]["judgement"] == "success", f"Review {file} step {step}")
        checks = report["kernel_reports"]
        require(set(checks) == kernels and all(v["judgement"] == "success" for v in checks.values()),
                f"Review {file} kernel verdicts.")
    print("Recorded audits match. Both macOS Comparator reports accepted, sandboxed=false.")


def share(root, packages, rows):
    result = []
    for p in packages:
        name = p["name"]
        directory = root if name == "mathlib" else root / ".lake/packages" / name
        def git(*args):
            return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()
        require(git("rev-parse", "HEAD") == p["rev"], f"Unexpected {name} commit.")
        require(not git("status", "--porcelain", "--untracked-files=no"), f"Modified {name} checkout.")
        require(digest(directory / "LICENSE") == rows[name]["license_sha256"], f"{name} license mismatch.")
        item = {k: p[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
        result.append({**item, "type": "path", "dir": str(directory)})
    require((root / ".lake/build/lib/lean/Mathlib/Analysis/Matrix/PosDef.olean").is_file(),
            "Missing Mathlib build cache.")
    path = OUT / ".lake/package-overrides.json"
    overrides = {"schemaVersion": "1.2.0", "packages": result}
    if path.exists():
        require(read_json(path) == overrides, "Keeping existing, different Lake overrides.")
    else:
        path.parent.mkdir(exist_ok=True)
        with path.open("x") as file:
            json.dump(overrides, file, indent=2)
            file.write("\n")
    print(f"Lake overrides verified for {len(result)} packages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Configure the given prebuilt Mathlib checkout.")
    args = parser.parse_args()
    locked_packages, sources = check_source()
    check_report()
    if args.mathlib is not None:
        share(args.mathlib.expanduser().resolve(strict=True), locked_packages, sources)
