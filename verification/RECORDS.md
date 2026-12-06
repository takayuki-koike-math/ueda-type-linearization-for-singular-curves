# Verification records

The archived records identify the commands and outcomes of the recorded Round 79 runs. Five files used machine-specific directory names. The copies here use `<REPOSITORY>` for the verification checkout, `<ADDENDUM>` for the separate addendum directory, and `<ELAN_BIN>` for the executable directory. The driver’s `log_sha256` and `round79_result_sha256` fields identify the corresponding files here. The commands, exit codes, elapsed times, and outcomes are preserved with these path abbreviations.

| File (relative to this directory) | SHA-256 before path abbreviation |
| --- | --- |
| [publication_driver/driver/RESULT.json](publication_driver/driver/RESULT.json) | `86f0dda11088bbe0a54bdca5b0342be85a9f573fe6dbecf17cffab755b53e939` |
| [publication_driver/driver/round79_build_and_audits.log](publication_driver/driver/round79_build_and_audits.log) | `c5a09e2a196669250cb6c807fe0cb970610bf2ace82485aae3c04acd17bf5184` |
| [publication_driver/driver_console.log](publication_driver/driver_console.log) | `2d23f12e24db1ef043d536cb0bfa5c5dc206637e82a7448498edfeee69995cc3` |
| [publication_driver/round79/RESULT.json](publication_driver/round79/RESULT.json) | `4e9cbc6b261ce4122305726f9dd3e8dc55e692278a8c003fbbe8c0c386a4ad5d` |
| [round79/evidence/verification/RESULT.json](round79/evidence/verification/RESULT.json) | `ebf2dbc769af3587c4b8dd76ed8060c7ee068f623f9fa65c071b975c22c69e1d` |

The two distribution inventories (`PUBLICATION_MANIFEST.json` and `verification/round79/MANIFEST.json`) cover the corresponding files as distributed here. The original source inventory and all source files it identifies retain their original bytes.
