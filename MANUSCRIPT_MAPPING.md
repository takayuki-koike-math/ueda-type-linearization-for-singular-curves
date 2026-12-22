# From the manuscript to the Lean declarations

The four final statements correspond to Theorems 1.1 and 1.2 on page 2 of the [preprint](https://arxiv.org/abs/2612.09133). Use `import UedaSupplement`. The short names below expose the original declarations; the original names also remain available.

| Manuscript | Flat extension | Entry point | Original declaration in `Ueda.Manuscript` |
| --- | --- | --- | --- |
| 1.1 | Normal class | `UedaSupplement.theorem_1_1` | `theorem_1_1_normalization_foundations_from_anns` |
| 1.1 | Any given extension `L` | `UedaSupplement.theorem_1_1_arbitrary` | `theorem_1_1_normalization_foundations_arbitrary_from_anns` |
| 1.2 | Normal class | `UedaSupplement.theorem_1_2` | `theorem_1_2_riemann_from_anns` |
| 1.2 | Any given extension `L` | `UedaSupplement.theorem_1_2_arbitrary` | `theorem_1_2_riemann_arbitrary_from_anns` |

The original proofs are in [UedaEndpoints.lean](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/UedaEndpoints.lean) and [UedaRiemann.lean](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/UedaRiemann.lean) in the fixed ANNS dependency. No additional background theorem is an argument to any of these four statements.

## Hypotheses and conclusions

All four statements retain the Hausdorff complex surface, the compact connected reduced analytic curve $C$, the presentation of its normal sheaf via the conormal sheaf and the unitarity of the normal class. The ordinary Picard theory is the sheaf-and-gluing construction on $C$. The two variants for a given `L` use `InfiniteType` with `L.val` in place of `InfiniteTypeOfNormal`. They impose no additional restriction on this extension.

- **Theorem 1.1.** The normal class has finite order $m$. Infinite type is equivalent to each of three conclusions. These are a finite defining system with locally constant $m$-th roots of unity as transitions, a proper surjective holomorphic map from a neighborhood onto the disc with zero divisor $mC$, and a finite flat defining system. Local irreducibility is unnecessary.
- **Theorem 1.2.** The curve is locally irreducible everywhere. The unitary normal class satisfies the Diophantine condition for the given Euclidean Picard metric `d`. Infinite type is equivalent to a finite flat defining system. The $U(1)$-valued transition functions are locally constant, including on disconnected overlaps.

## How the background results enter

1. [`Ueda.Background.cartanTheoremB_from_anns`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/UedaEndpoints.lean) supplies [A03 in full](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Background/CartanBAnalyticExtension.lean). [`Oka.Stein.UedaBridge.cartanB`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/UedaCartan.lean) transports the result to the Ueda structure sheaf. The resulting `surfaceCartanCore_from_anns X` supplies the Cartan record in all four statements.
2. [Finite normalization (C12)](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Normalization/ProvedNormalization.lean) gives the normalization used in Theorem 1.2. Compactness and local irreducibility give a compact Riemann surface homeomorphic to $C$. [ANNS Riemann-surface theorem](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNS/Riemann/Triangulation.lean) triangulates this surface. The [finite reindexing](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/TriangulationBridge.lean) numbers the vertices by `Fin n`.
3. [`curveTriangulation_of_anns`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/CurveBridge.lean) transports the triangulation to $C$. The [proof specialized to this curve](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/LocalizedEndpoints.lean) uses it for the flat-class metric and unitary presentation and obtains the normalization-source metric directly from the compact Riemann surface theorem. [`compactRiemannTriangulable_from_anns`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ANNS/UedaRiemann.lean) supplies the last background argument of `theorem_1_2_riemann` and `theorem_1_2_riemann_arbitrary`.

**Scope of A04.** Neither final statement for 1.2 takes a triangulation theorem or a triangulation of $C$ as an argument. The original A04 also covers locally reducible curves. This package reorganization does not establish or connect that full statement. The [earlier versions of Theorem 1.2](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean) still accept A04. The auxiliary `fullA04_of_anns` in `CurveBridge.lean` is a conditional conversion that requires a triangulation theorem for all such curves. The four final results do not use that conversion.

## Source continuity and checks

The common modules originated in the [previous published supplement](history/README.md). ANNS preserves their proof statements and bodies, with the changes described in its [source record](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/docs/UEDA_SOURCES.md): line-ending normalization and an import of its Chapter II copy of Siegel’s majorant theorem. The [architecture note](docs/ARCHITECTURE.md) explains why only one package owns these modules in the current build.

The [historical final-theorem audit](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) starts with the types of the earlier declarations, supplies the proved Cartan record and, for 1.2, removes the A04 binder after checking that the conclusion is independent of that binder. It then checks definitional equality with each final type and inspects the axioms of the proofs.

The current [audit](Verification/Audit.lean) checks the reorganized package and its public wrappers. The [migration inventory](Verification/MIGRATION.json) records the source comparison. Historical audit output is not evidence of a new build. See the [reproduction instructions](REVERIFY_JA.md) and the [history guide](history/README.md).
