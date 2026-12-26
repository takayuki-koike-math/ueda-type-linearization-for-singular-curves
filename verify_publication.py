#!/usr/bin/env python3
"""Verify the pinned, shared-core Ueda supplement (Python 3.10+, Git, Lean/Lake)."""

from __future__ import annotations

import argparse
import datetime as dt
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ANNS = "113fc6c5c06e11cce6272a2432dfe3c3284423e9"
MATHLIB = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
HISTORICAL = "93f9337745c16a3e8a3b735a3163d0e5160443fc"
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc1"
ENTRY = "UedaTypeLinearization.ANNS.UedaRiemann"
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
NAMES = ["theorem_1_1", "theorem_1_1_arbitrary", "theorem_1_2", "theorem_1_2_arbitrary"]


def read(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def save(path: Path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def sha(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True, encoding="utf-8").strip()


def integrity():
    manifest = read(ROOT / "SOURCE_MANIFEST.json")
    if manifest["schema_version"] != 1:
        raise RuntimeError("Unsupported source manifest")
    for name, digest in manifest["files"].items():
        path = ROOT / name
        if not path.resolve().is_relative_to(ROOT) or not path.is_file() or sha(path) != digest:
            raise RuntimeError("Source integrity mismatch: " + name)
    owned = {p.relative_to(ROOT).as_posix() for d in ("UedaSupplement", "Verification")
             for p in (ROOT / d).rglob("*.lean")} | {"UedaSupplement.lean"}
    if owned != set(manifest["lean_files"]):
        raise RuntimeError("The local Lean source inventory changed")
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise RuntimeError("Unexpected toolchain")
    lake = read(ROOT / "lake-manifest.json")
    pins = {p["name"]: p for p in lake["packages"]}
    if (lake["name"] != "uedaSupplement" or pins["anns"]["rev"] != ANNS
            or pins["anns"]["inputRev"] != ANNS or pins["mathlib"]["rev"] != MATHLIB
            or f'rev = "{ANNS}"' not in (ROOT / "lakefile.toml").read_text(encoding="utf-8").splitlines()):
        raise RuntimeError("Dependency pin mismatch")
    if any(p["type"] != "git" for p in pins.values()):
        raise RuntimeError("An unpinned local dependency was added")
    assumptions = read(ROOT / "Verification/ASSUMPTIONS.json")
    if (assumptions["anns_revision"] != ANNS or assumptions["historical_revision"] != HISTORICAL
            or assumptions["external_background_theorem_arguments"]
            or any(row["extra_background_arguments"] for row in assumptions["endpoints"])
            or [x["name"] for x in assumptions["endpoints"]] != ["UedaSupplement." + n for n in NAMES]):
        raise RuntimeError("The endpoint inventory changed")
    migration = read(ROOT / "Verification/MIGRATION.json")
    if migration["anns_revision"] != ANNS or migration["paper_revision"] != HISTORICAL:
        raise RuntimeError("Migration record pin mismatch")
    for obsolete in ("LeanProjects", "UedaTypeLinearization", "SiegelMajorant"):
        if (ROOT / obsolete).exists():
            raise RuntimeError("Remove obsolete local package before checking: " + obsolete)
    return {"files": len(manifest["files"]), "local_lean_files": len(owned),
            "manifest_sha256": sha(ROOT / "SOURCE_MANIFEST.json")}


def dependencies():
    result = {}
    for package in read(ROOT / "lake-manifest.json")["packages"]:
        folder = ROOT / ".lake/packages" / package["name"]
        if capture(["git", "rev-parse", "HEAD"], folder) != package["rev"]:
            raise RuntimeError("Wrong dependency revision: " + package["name"])
        if capture(["git", "status", "--porcelain", "--untracked-files=no"], folder):
            raise RuntimeError("Modified dependency: " + package["name"])
        # Lake's ignored build artifacts are allowed; extra source overlays are not.
        extras = capture(["git", "ls-files", "--others", "--exclude-standard"], folder).splitlines()
        if any(p.endswith((".lean", ".toml")) for p in extras):
            raise RuntimeError("Untracked source overlay in dependency: " + package["name"])
        result[package["name"]] = package["rev"]
    return result


def closure():
    folder = ROOT / ".lake/packages/anns"
    expected = read(ROOT / "Verification/MIGRATION.json")["current_anns_transitive_closure"]
    shared, external = set(expected["modules"]), set(expected["direct_external_imports"])
    if any(m.split(".")[0] not in {"Mathlib", "Init"} for m in external):
        raise RuntimeError("Unexpected dependency in the shared proof inventory")
    graph, imports, hashes, todo = {}, set(), {}, [ENTRY]
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        path = folder / (module.replace(".", "/") + ".lean")
        data = path.read_bytes()
        deps = set(IMPORT.findall(data.decode("utf-8")))
        hashes[module] = hashlib.sha256(data).digest()
        graph[module] = deps & shared
        imports.update(deps - shared)
        todo.extend(graph[module])
    if set(graph) != shared or len(graph) != 820 or imports != external:
        raise RuntimeError("Shared source import closure changed")
    # The proof graph may use only the recorded shared modules, Init and Mathlib.
    # TopologicalSorter raises CycleError for any cycle, including a self-import.
    graphlib.TopologicalSorter(graph).prepare()
    digest = hashlib.sha256()
    for name in sorted(shared):
        digest.update(name.encode("utf-8") + bytes(1) + hashes[name])
    if digest.hexdigest() != expected["sources_sha256"]:
        raise RuntimeError("Shared proof source digest changed")
    return sorted(shared)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integrity-only", action="store_true", help="Check local hashes and metadata only; no Lean proof checking")
    parser.add_argument("--fetch-cache", action="store_true", help="Fetch the mathlib cache needed by the selected theorem closure")
    parser.add_argument("--require-clean", action="store_true", help="Reject existing local or shared ANNS build outputs")
    args = parser.parse_args()
    if args.integrity_only and (args.fetch_cache or args.require_clean):
        parser.error("--integrity-only does not build or download anything")
    checked = integrity()
    print("LOCAL SOURCE INTEGRITY PASSED: " + json.dumps(checked), flush=True)
    if args.integrity_only:
        return 0
    if not shutil.which("lake"):
        raise RuntimeError("lake is not on PATH; see REVERIFY_JA.md")
    lake = "lake"
    caches = {p: (ROOT / p).exists() for p in (".lake/build", ".lake/packages/anns/.lake/build")}
    if args.require_clean and any(caches.values()):
        raise RuntimeError("Existing project/ANNS build outputs; use a fresh checkout for --require-clean")
    out = ROOT / "publication_verification_runs" / dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S_%fZ")
    out.mkdir(parents=True)
    result = {"schema_version": 1, "state": "RUNNING", "anns_revision": ANNS,
              "mathlib_revision": MATHLIB, "historical_revision": HISTORICAL,
              "source_integrity": checked, "build_outputs_present_at_start": caches,
              "fresh_project_and_anns_build": False, "completed_build": False,
              "mathlib_bootstrapped_from_source": False,
              "commands": [], "endpoints": ["UedaSupplement." + n for n in NAMES]}
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "1")

    def execute(label, command):
        log = out / (label + ".log")
        started = time.monotonic()
        print("Running " + label, flush=True)
        with log.open("w", encoding="utf-8") as stream:
            process = subprocess.Popen(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
            while True:
                try:
                    code = process.wait(timeout=30)
                    break
                except subprocess.TimeoutExpired:
                    print(label + ": still running", flush=True)
        result["commands"].append({"label": label, "command": list(map(str, command)), "exit_code": code,
                                   "elapsed_seconds": round(time.monotonic() - started, 3),
                                   "log": log.name, "log_sha256": sha(log)})
        save(out / "RESULT.json", result)
        if code:
            raise RuntimeError("Failed " + label + "; see " + str(log))
        return log.read_text(encoding="utf-8")

    save(out / "RESULT.json", result)
    try:
        version = execute("lean_version", [lake, "env", "lean", "--version"])
        if "version 4.37.0-rc1" not in version:
            raise RuntimeError("Unexpected Lean version")
        if args.fetch_cache:
            external = read(ROOT / "Verification/MIGRATION.json")["current_anns_transitive_closure"]["direct_external_imports"]
            modules = sorted(m for m in external if m.startswith("Mathlib."))
            execute("mathlib_cache", [lake, "exe", "cache", "get", *modules])
        result["dependencies"] = dependencies()
        result["shared_source_modules"] = len(closure())
        result["shared_import_graph_acyclic"] = True
        result["shared_source_digest_checked"] = True
        execute("build", [lake, "build", "UedaSupplement"])
        result["completed_build"] = True
        result["fresh_project_and_anns_build"] = not any(caches.values())
        audit = execute("audit", [lake, "env", "lean", "Verification/Audit.lean"])
        if audit.count("Round 84 match") != 4 or audit.count("PASS wrapper") != 4:
            raise RuntimeError("Incomplete theorem type/axiom audit")
        if not all("UedaSupplement." + name in audit for name in NAMES):
            raise RuntimeError("Missing paper-facing theorem in audit")
        origins = execute("origins", [lake, "env", "lean", "Verification/Origins.lean"])
        if "PASS origins | 820 modules" not in origins:
            raise RuntimeError("Incomplete source-origin audit")
        if dependencies() != result["dependencies"] or integrity() != checked:
            raise RuntimeError("Sources or dependencies changed during verification")
        result.update(state="PASSED", original_type_comparisons=4, wrapper_type_comparisons=4,
                      allowed_axioms=["propext", "Classical.choice", "Quot.sound"],
                      external_background_theorem_arguments=[], general_a04_proved=False)
    except BaseException as exc:
        result.update(state="FAILED", error=str(exc))
        raise
    finally:
        save(out / "RESULT.json", result)
    print("SHARED-CORE VERIFICATION PASSED: " + str(out), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
