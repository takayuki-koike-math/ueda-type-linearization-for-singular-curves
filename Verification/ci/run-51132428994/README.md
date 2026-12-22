# CI verification record: run 51132428994

[GitHub Actions run](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/actions/runs/51132428994) · [Published result](../../RESULT.json)

The `verify` job completed successfully. It built the paper interface and all 820 shared modules from the pinned ANNS dependency with no project or ANNS build output present at the start. It used the mathlib cache; this was not a rebuild of Lean or mathlib from source.

The [theorem audit](audit.log) records four comparisons with the earlier theorem signatures and four comparisons of the paper-facing wrappers. Each reports only `propext`, `Classical.choice` and `Quot.sound`. The [origin audit](origins.log) reports 820 shared modules. The subsequent migration-provenance check passed; its output is preserved in the [full job log](job_157906386415.log) and [extraction record](EXTRACTION.json).

## Which source was tested

| Identifier | Value |
| --- | --- |
| PR head | `1fe728cfa58e19ce9c58abd0f44dc05338df6870` |
| Actual PR merge checkout | `5dcf51cbf9dba077aa544e4dcfe12d29024b9eec` |
| Tested source tree | `75efca2dda3cc86da3918414b202e87c5502d5d5` |
| Source-manifest SHA-256 | `867dbeb5611be56efb0199ddca43fc65f3bb75dedb2ed76a055fdd48f6aeb269` |

The publication commit adds evidence to the tested source; it is not itself the commit named in the CI run. The source manifest and the files it inventories are unchanged by this evidence publication.

## Files and byte fidelity

- [original-result.json](original-result.json) preserves the recovered CI result without publication annotations. [METADATA.json](METADATA.json) preserves the run and job metadata.
- [build.log](build.log), [audit.log](audit.log), [origins.log](origins.log) and [lean_version.log](lean_version.log) match the original log SHA-256 values recorded by the CI verifier. They were recovered from the printed log groups by removing GitHub timestamp prefixes and the extra newline added by printing.
- [mathlib_cache.normalized.log](mathlib_cache.normalized.log) is the recovered printed text of the cache step. **Its bytes do not match the original `mathlib_cache.log` hash.** The original hash is retained in the result; the saved text has its own hash and is explicitly marked as nonmatching.
- [job_157906386415.log](job_157906386415.log) is the full UTF-8 job text returned by the GitHub tool, including timestamp prefixes. No identity with the bytes of a GitHub ZIP download is claimed.
- [EXTRACTION.json](EXTRACTION.json) records the extraction and hash comparisons. Its `result: "RESULT.json"` refers to the recovered input now saved here as `original-result.json`.

In the published result, `commands[].log` retains the original filename in the CI workspace. Follow `captured_logs[].path` for the saved public copies; those paths are relative to `Verification/RESULT.json`. Original command hashes have not been replaced by hashes of normalized output.

The earlier local attempts remain recorded separately in [INITIAL_BUILD.json](../../INITIAL_BUILD.json) and [local-build/](../../local-build/). Their memory-limit failures are historical observations and are not relabeled as successful runs.
