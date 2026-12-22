# Shared proof modules and provenance

## Current organization

The Lake package in this repository is named `uedaSupplement`; its library is `UedaSupplement` and its public entry point is `import UedaSupplement`. Its dependency is the fixed ANNS commit `261e275fb5fe127d4ba31caf71fb818cb1623b88` (v0.87.0).

| Part | Build owner | Purpose |
| --- | --- | --- |
| `UedaSupplement` | This repository | Paper entry points and short names for the four final declarations |
| `UedaTypeLinearization.*` | The pinned ANNS dependency | The paper-specific proof development and its supporting modules |
| `Oka.*`, `ANNS.Riemann.*`, `ANNS.ChapterII.Siegel.*` | The pinned ANNS dependency | Shared analytic, topological and majorant-series results |
| Manuscript mapping and verification runner | This repository | Explain the statements and check the package being distributed |
| Earlier complete supplement | Commit `93f9337745c16a3e8a3b735a3163d0e5160443fc` | Preserve the original source layout, optional modules and recorded checks |

Only ANNS owns the `UedaTypeLinearization` modules in the current Lake build. The consumer package has a different name and imports the required module, `UedaTypeLinearization.ANNS.UedaRiemann`, rather than adding a second standalone copy or importing the entire `ANNS.Ueda` application library.

## Origin of the shared code

ANNS incorporated 554 modules from the [published supplement](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/UedaTypeLinearization/UedaTypeLinearization), which had 582 modules under that directory. Its [source record](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/docs/UEDA_SOURCES.md) identifies the original commit and Apache-2.0 license. Comparing those directories at the two fixed commits gives:

| Comparison | Files |
| --- | ---: |
| Identical bytes | 481 |
| Same content after converting line endings to LF | 72 |
| Changed import and explanatory comment in `Theorem38Batch.lean` | 1 |
| Present only in the earlier supplement | 28 |

These counts concern the `UedaTypeLinearization/` directory, not all Lean files in either repository. The 28 remaining files are available in the historical snapshot; the current entry points use the supporting modules included in ANNS. Removing duplicate active sources is not a claim that every older auxiliary entry point has been ported to the new package. The [migration inventory](../Verification/MIGRATION.json) records the comparison.

`Theorem38Batch.lean` now imports `ANNS.ChapterII.Siegel.SiegelMajorantTheorem`. The Chapter II copy preserves the `SiegelMajorant` namespace and includes import adjustments and small proof-script cleanups relative to the earlier standalone project. It is the copy used by this configuration. The source and license notices for the supporting modules remain in [ANNS](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/docs/THIRD_PARTY_NOTICES.md).

## Mathematical ownership and dependency direction

The paper remains the primary mathematical reference. The singular-curve arguments originated in this supplement and are now distributed as shared modules in ANNS. Their physical location in that dependency does not make them an independent proof from the lecture notes.

In particular, ANNS’s [smooth-curve linearization application](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNSUeda/Linearization.lean) calls the singular-curve endpoints from this development. The supplement continues to expose the original singular-curve endpoints, including their original geometric and arithmetic hypotheses. It does not replace them with the smooth-curve application.

The shared configuration avoids a circular Lake dependency: ANNS contains the proof modules it needs, and this small consumer package depends on ANNS. Returning the proof implementation to a separately maintained paper package while keeping ANNS’s applications would require a coordinated split of foundations and applications. That larger extraction is not part of this reorganization.

## Scope of the reorganization

The new entry names are:

- `UedaSupplement.theorem_1_1`
- `UedaSupplement.theorem_1_1_arbitrary`
- `UedaSupplement.theorem_1_2`
- `UedaSupplement.theorem_1_2_arbitrary`

The four original `Ueda.Manuscript` declarations remain available. [Their full names, hypotheses and conclusions](../MANUSCRIPT_MAPPING.md) are unchanged in the shared source modules.

Cartan B is supplied by the existing ANNS/Oka bridge. For Theorem 1.2, the existing normalization argument and the finite triangulation of its compact Riemann surface are retained. This change does not discharge the original global A04 for every compact reduced analytic curve, nor does it add a connection to ANNS’s more general triangulation results.

## Coordinating future changes with Codex

Develop changes to shared proofs and general background results in ANNS first. Keep the paper’s entry points and manuscript correspondence in this repository. When a reviewed ANNS revision is ready, update the supplement on a separate branch:

1. Pin the reviewed ANNS commit explicitly in the Lake configuration and manifest; review any required Lean or mathlib changes at the same time.
2. Refresh the migration record, import-closure inventory and source-origin expectations to match that exact revision. Update revision constants and source links deliberately rather than only changing the dependency line.
3. Review the four public theorem statements against the manuscript and preserve the documented hypotheses. Update the source manifest after reviewing the intended edits.
4. Run the build, theorem-type comparisons, axiom audit and source-origin audit, then record the results for that configuration before merging.

A handoff between Codex sessions should include both repository commit IDs, the branch, the intended theorem or API change, and the verification results. Do not use an unreviewed `lake update` to follow a moving `main` branch. The supplement should always identify the exact shared implementation it uses.

## Verification and historical records

The current verification must build this package with the fixed dependency and check its theorem signatures and axiom dependencies in [Verification/Audit.lean](../Verification/Audit.lean). Earlier successful runs are evidence about the earlier configuration only. The [reproduction guide](../REVERIFY_JA.md) explains the current commands; the [history guide](../history/README.md) links to the previous source and records.

The source provenance, mathematical scope and build result are separate facts. Agreement of source text does not by itself replace a build of the new dependency configuration, and Lean’s checks do not replace mathematical review of the correspondence with the paper.

The source comparison can also be reproduced with `python3 scripts/check_migration.py`
after the pinned ANNS checkout is available. It compares the old Git snapshot with
the shared sources and checks the import closure against the recorded inventory.
If a shallow clone does not contain the old commit, first run
`git fetch origin 93f9337745c16a3e8a3b735a3163d0e5160443fc`.
