#!/usr/bin/env python3
"""Reproduce the source comparison with the immutable pre-migration Git snapshot.

Requires the historical commit object and the pinned .lake/packages/anns checkout.
This is a source/provenance check, not a Lean proof check.
"""
from pathlib import Path
import difflib
import io
import json
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
RECORD = json.loads((ROOT / "Verification/MIGRATION.json").read_text(encoding="utf-8"))
OLD_PREFIX = "LeanProjects/UedaTypeLinearization/UedaTypeLinearization/"
ANNS = ROOT / ".lake/packages/anns"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def normalize(data):
    return data.decode("utf-8").replace("\r\n", "\n")


def main():
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ANNS, text=True).strip()
    if revision != RECORD["anns_revision"]:
        raise RuntimeError("Check out the pinned ANNS revision before comparing sources")
    try:
        archive = git("archive", RECORD["paper_revision"], "LeanProjects")
    except subprocess.CalledProcessError as exc:
        raise RuntimeError("Historical object missing. Run: git fetch origin " + RECORD["paper_revision"]) from exc
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        old = {m.name[len(OLD_PREFIX):]: tar.extractfile(m).read()
               for m in tar.getmembers()
               if m.isfile() and m.name.startswith(OLD_PREFIX) and m.name.endswith(".lean")}
        siegel = tar.extractfile("LeanProjects/SiegelMajorant/SiegelMajorant/SiegelMajorantTheorem.lean").read()
    new = {p.relative_to(ANNS / "UedaTypeLinearization").as_posix(): p.read_bytes()
           for p in (ANNS / "UedaTypeLinearization").rglob("*.lean")}
    same, endings, changed = [], [], []
    for name in sorted(old.keys() & new.keys()):
        if old[name] == new[name]:
            same.append(name)
        elif normalize(old[name]) == normalize(new[name]):
            endings.append(name)
        else:
            changed.append(name)
    legacy = sorted(old.keys() - new.keys())
    counts = {"anns": len(new), "paper": len(old), "same_bytes": len(same),
              "only_CRLF_LF": len(endings), "substantive_changed_files": len(changed), "paper_only": len(legacy)}
    if counts != RECORD["counts"] or new.keys() - old.keys():
        raise RuntimeError("Source comparison differs from the migration record: " + str(counts))
    if endings != RECORD["CRLF_LF"] or legacy != RECORD["paper_only"] or changed != RECORD["substantive_changed_files"]:
        raise RuntimeError("Changed-file inventory mismatch")
    diff = "".join(difflib.unified_diff(normalize(old["Theorem38Batch.lean"]).splitlines(keepends=True),
                                      normalize(new["Theorem38Batch.lean"]).splitlines(keepends=True),
                                      fromfile="paper/Theorem38Batch.lean", tofile="anns/Theorem38Batch.lean"))
    if diff != RECORD["substantive_diff"]:
        raise RuntimeError("Unexpected change to the shared proof code")
    for name in ("ANNS/UedaEndpoints.lean", "ANNS/UedaRiemann.lean"):
        if old[name] != new[name]:
            raise RuntimeError("The final declaration source changed: " + name)
    actual_siegel = normalize((ANNS / "ANNS/ChapterII/Siegel/SiegelMajorantTheorem.lean").read_bytes())
    expected_siegel = normalize(siegel).replace("public import SiegelMajorant.", "public import ANNS.ChapterII.Siegel.")
    if actual_siegel != expected_siegel:
        raise RuntimeError("Unexpected change to the terminal Siegel module")
    imports = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
    seen, todo = set(), [RECORD["entry"]]
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        text = (ANNS / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        todo.extend(m for m in imports.findall(text) if m.split(".")[0] in {"ANNS", "Oka", "UedaTypeLinearization"})
    expected = set(RECORD["current_anns_transitive_closure"]["modules"])
    vendored = {"UedaTypeLinearization." + n[:-5].replace("/", ".") for n in new}
    if seen != expected or {m for m in seen if m.startswith("UedaTypeLinearization.")} != vendored:
        raise RuntimeError("The main theorem import closure changed")
    print("MIGRATION SOURCE COMPARISON PASSED: " + json.dumps(counts))
    print(f"The shared closure has {len(seen)} modules; the 28 historical-only modules are outside it.")


if __name__ == "__main__":
    main()
