# Manuscript mapping for Round 85

The four final statements correspond to Theorems 1.1 and 1.2 on page 2 of the [preprint](https://arxiv.org/abs/2612.09133). Import `UedaTypeLinearization.ANNS.UedaRiemann`. The names below are fully qualified.

| Manuscript | Flat extension | Lean declaration | Additional background theorem arguments |
| --- | --- | --- | --- |
| [1.1](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) | Normal class | `Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns` | None |
| [1.1](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) | Any given extension `L` | `Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns` | None |
| [1.2](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) | Normal class | `Ueda.Manuscript.theorem_1_2_riemann_from_anns` | None |
| [1.2](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) | Any given extension `L` | `Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns` | None |

## Hypotheses and conclusions

All four statements retain the Hausdorff complex surface, the compact connected reduced analytic curve $C$, the presentation of its normal sheaf via the conormal sheaf and the unitarity of the normal class. The ordinary Picard theory is the sheaf-and-gluing construction on $C$. The two variants for a given `L` use `InfiniteType` with `L.val` in place of `InfiniteTypeOfNormal`. They impose no additional restriction on this extension.

- **Theorem 1.1.** The normal class has finite order $m$. Infinite type is equivalent to each of three conclusions. These are a finite defining system with locally constant $m$-th roots of unity as transitions, a proper surjective holomorphic map from a neighborhood onto the disc with zero divisor $mC$, and a finite flat defining system. Local irreducibility is unnecessary.
- **Theorem 1.2.** The curve is locally irreducible everywhere. The unitary normal class satisfies the Diophantine condition for the given Euclidean Picard metric `d`. Infinite type is equivalent to a finite flat defining system. The $U(1)$-valued transition functions are locally constant, including on disconnected overlaps.

## How the background results enter

1. [`Ueda.Background.cartanTheoremB_from_anns`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) supplies [A03 in full](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/CartanBAnalyticExtension.lean). [`Oka.Stein.UedaBridge.cartanB`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaCartan.lean) transports the result to the Ueda structure sheaf. The resulting `surfaceCartanCore_from_anns X` supplies the Cartan record in all four statements.
2. [Finite normalization (C12)](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Normalization/ProvedNormalization.lean) gives the normalization used in Theorem 1.2. Compactness and local irreducibility give a compact Riemann surface homeomorphic to $C$. [ANNS v0.57.0](https://github.com/takayuki-koike-math/anns-lean/blob/edf3c31f61e1a49cb22970c746db82ac55ab1f6c/ANNS/Riemann/Triangulation.lean) triangulates this surface. The [finite reindexing](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/TriangulationBridge.lean) numbers the vertices by `Fin n`.
3. [`curveTriangulation_of_anns`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/CurveBridge.lean) transports the triangulation to $C$. The [proof specialized to this curve](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/LocalizedEndpoints.lean) uses it for the flat-class metric and unitary presentation and obtains the normalization-source metric directly from the compact Riemann surface theorem. [`compactRiemannTriangulable_from_anns`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) supplies the last background argument of `theorem_1_2_riemann` and `theorem_1_2_riemann_arbitrary`.

**Scope of A04.** Neither final statement for 1.2 takes a triangulation theorem or a triangulation of $C$ as an argument. The original A04 also covers locally reducible curves. Its full statement remains unproved here. The [Round 84 versions of Theorem 1.2](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean) still accept A04. The auxiliary `fullA04_of_anns` in `CurveBridge.lean` is a conditional conversion that requires a triangulation theorem for all such curves. The four final results do not use that conversion.

## Type comparison

The [Lean audit](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) starts with the types of the [Round 84 declarations](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean). It supplies the proved Cartan record and, for 1.2, removes the A04 binder after checking that the conclusion is independent of that binder. It checks definitional equality with each final type and inspects the axioms of the proofs. The [input inventory](ASSUMPTIONS2_STANDARD.json) records the scope of this comparison.
