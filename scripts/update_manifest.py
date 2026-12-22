#!/usr/bin/env python3
"""Refresh source hashes after reviewing an intentional source/documentation change."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCES = [
    ".gitattributes", ".gitignore", "LICENSE", "README.md", "MANUSCRIPT_MAPPING.md",
    "FORMALIZATION_INDEX_JA.md", "REVERIFY_JA.md", "lean-toolchain", "lakefile.toml",
    "lake-manifest.json", "UedaSupplement.lean", "verify_publication.py",
]
for folder in ("UedaSupplement", "docs", "history", "scripts", ".github"):
    SOURCES.extend(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).rglob("*")
                   if p.is_file() and "__pycache__" not in p.parts)
SOURCES.extend(["Verification/Audit.lean", "Verification/Origins.lean",
                "Verification/ASSUMPTIONS.json", "Verification/MIGRATION.json"])
files = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in sorted(set(SOURCES))}
manifest = {"schema_version": 1, "description": "Integrity inventory of current sources and documentation; not a proof-checking result.",
            "files": files, "lean_files": [name for name in files if name.endswith(".lean")]}
(ROOT / "SOURCE_MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
print(f"Recorded {len(files)} source files. Run verify_publication.py after this update.")
