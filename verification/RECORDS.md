# Verification records

## Round 85

The [current record](round85/RESULT.json) identifies the compiler, ANNS commit, dependency revisions, nine compiled modules, 607 reused modules, audit commands and SHA-256 hashes. The [signature audit](round85/UedaTypeLinearization_AuditANNSFinal.log) checks four final declarations. The [project audit](round85/AuditAllSources85.log) covers every declaration in the 616 project modules. The two example checks import the [dedicated module](round85/README.log) and the [project root](round85/Root.log).

The command paths use `<REPOSITORY>` and `<ELAN_HOME>` for the checkout and the Elan directory. Log hashes cover the original output. Selected logs accompany the record. The other checks can be run with the [publication verifier](../verify_publication.py).

## Round 84 archive

The verification runs were recorded before this repository was prepared. Five text files used machine-specific paths. The copies here use `<REPOSITORY>` for the verification checkout, `<ADDENDUM>` for the separate addendum directory, and `<ELAN_BIN>` for the directory containing the executable. Command arguments, exit codes, timings and outcomes are preserved with these path abbreviations. The driver’s `log_sha256` and `round84_result_sha256` fields identify the corresponding files in this repository.

| File (relative to this directory) | SHA-256 before path abbreviation |
| --- | --- |
| [publication_driver/driver/RESULT.json](publication_driver/driver/RESULT.json) | `66f38489f4593ffeab9392edfd6c57757527c4d3469747ae76985e0556e586a0` |
| [publication_driver/driver/round84_build_and_audits.log](publication_driver/driver/round84_build_and_audits.log) | `9825e33f1b7dff425d2f44c9da467be84e5d0c28cc077607a5a1781792600457` |
| [publication_driver/driver_console.log](publication_driver/driver_console.log) | `07d7950fbca99c991ac434d1d2b1723f2140199e6918e1603ac73109cd89b9bd` |
| [publication_driver/round84/RESULT.json](publication_driver/round84/RESULT.json) | `eaadaee42f1f0495989a7a223e796951ecf7cee96d59173c209953df800ebf89` |
| [round84/evidence/verification/RESULT.json](round84/evidence/verification/RESULT.json) | `de24e73bc81a79873b07a30115f609f819ff79fad14005d8b3c16f438690f0da` |

The root publication inventory and `round84/MANIFEST.json` cover the files as distributed here. The source inventory and each file it identifies retain their original bytes.
