#!/usr/bin/env python3
"""Expose small verification records and text logs in CI without paid artifacts."""
from pathlib import Path

root = Path(__file__).resolve().parents[1]
runs = sorted((root / "publication_verification_runs").glob("*/RESULT.json"))
if not runs:
    print("No verification run record was produced.")
else:
    result = runs[-1]
    print("VERIFICATION_RESULT_JSON_START")
    print(result.read_text(encoding="utf-8"))
    print("VERIFICATION_RESULT_JSON_END")
    for log in sorted(result.parent.glob("*.log")):
        print(f"::group::{log.name}")
        print(log.read_text(encoding="utf-8", errors="replace"))
        print("::endgroup::")
