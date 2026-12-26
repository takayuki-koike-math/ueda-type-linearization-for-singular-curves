# Ueda-type linearization for singular curves

This repository contains supplementary Lean 4 code for Takayuki Koike’s preprint *Ueda-type linearization for singular curves* ([arXiv:2612.09133](https://arxiv.org/abs/2612.09133)). The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. In discussions with ChatGPT and Codex, the author also explained how to prove several background results used in the argument. OpenAI Codex generated the Lean code from the completed manuscript and the author’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, the author could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

Theorems 1.1 and 1.2, stated on page 2 of the submitted manuscript, concern a connected compact reduced analytic curve in a non-singular complex surface. **The four final Lean statements retain the geometric and arithmetic hypotheses and require no additional background theorem as an argument.** [Manuscript mapping](MANUSCRIPT_MAPPING.md) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

The entry point is the `UedaSupplement` library in this repository. After [building the project](#reproducing-the-checks), use:

```lean
import UedaSupplement

#check UedaSupplement.theorem_1_1
#check UedaSupplement.theorem_1_1_arbitrary
#check UedaSupplement.theorem_1_2
#check UedaSupplement.theorem_1_2_arbitrary
```

| Manuscript | Statement in the paper | Lean entry point |
| --- | --- | --- |
| Theorem 1.1 | If the unitary flat normal bundle has finite order $m$, infinite type is equivalent both to the existence of a defining system with locally constant $m$-th roots of unity as transitions and to the existence, on a neighborhood of the curve, of a proper surjective holomorphic map to the disc whose zero divisor is $mC$. The Lean statement also gives the equivalence with a finite flat defining system. | `UedaSupplement.theorem_1_1` |
| Theorem 1.2 | If the curve is locally irreducible everywhere and its unitary flat normal bundle is Diophantine for the specified Euclidean Picard metric, infinite type is equivalent to the existence of a defining system with locally constant $U(1)$-valued transitions. | `UedaSupplement.theorem_1_2` |

The `_arbitrary` variants give the same equivalences for any chosen unitary flat extension of the normal class. All four original declarations in `Ueda.Manuscript` remain available; their names and proof locations are listed in the [mapping](MANUSCRIPT_MAPPING.md).

## Shared proofs and mathematical inputs

The project pins [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/113fc6c5c06e11cce6272a2432dfe3c3284423e9). The proofs of Theorems 1.1 and 1.2 originated in this supplement. ANNS distributes them in `UedaTypeLinearization` alongside the analytic and topological results they use. The four declarations in [this repository](UedaSupplement/Theorems.lean) expose those proofs under the names above.

**Which results depend on which?** The paper imports the original singular-curve proofs. The smooth-curve application in ANNS also uses them. Neither the smooth-curve application nor ANNS’s examples using companion repositories enter the proofs of the four declarations. The [dependency check](verify_publication.py) follows all 820 shared modules to their imports in Lean and Mathlib and checks for cycles. See [architecture and provenance](docs/ARCHITECTURE.md).

**Cartan B (A03).** The [Cartan B bridge](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/UedaCartan.lean) uses the Oka library in ANNS to prove the full statement required here: every coherent analytic module sheaf on a Stein open domain in $\mathbb{C}^2$ has vanishing cohomology in every positive degree. This supplies A03 for both theorems.

**Triangulation (A04).** Theorem 1.2 already assumes local irreducibility. Its compact curve is therefore homeomorphic to its normalization, a compact Riemann surface. The [proof for this curve](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/CurveBridge.lean) transports a finite triangulation obtained from [`ANNS.Riemann.compact_riemann_triangulable`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/Riemann/Triangulation.lean). Neither version of Theorem 1.2 requires triangulation as an input. Theorem 1.1 needs no triangulation. **This reorganization does not prove or connect the original A04 for all compact reduced analytic curves, including locally reducible ones.** The four entry points use the established argument for the curve appearing in Theorem 1.2.

**Normalization (C12).** The [normalization construction](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/Normalization/ProvedNormalization.lean) gives a proper surjective holomorphic map with finite fibres. At a point where the full vanishing ideal is prime, the fibre consists of a single point. The mathematical discussion and source correspondence in the [historical supplement](history/README.md) remain available.

## Reproducing the checks

From the repository root, Python 3.10 or later can check the recorded integrity information without downloading dependencies:

```sh
python3 verify_publication.py --integrity-only
```

For the Lean checks, use Linux or WSL with Git, Python and Elan. The project pins Lean `4.37.0-rc1`, ANNS commit `113fc6c5c06e11cce6272a2432dfe3c3284423e9` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --fetch-cache
```

For a direct build of the library, run `lake build UedaSupplement` from the repository root. The verification runner additionally checks the public theorem types and their axiom dependencies in [Verification/Audit.lean](Verification/Audit.lean). Each run writes its own result and logs under `publication_verification_runs/`. These checks concern the formal statements; their correspondence with the manuscript remains a matter for mathematical review. [Detailed reproduction instructions, in Japanese](REVERIFY_JA.md)

The [v0.89.0 verification record](Verification/ANNS_089.json) describes an incremental check. All 820 shared source files match the previous pin. The two local library modules were compiled against the matching build artifacts, and Lean checked the public types, axiom dependencies and module origins. For a new build of both this package and the shared modules, run `python3 verify_publication.py --fetch-cache --require-clean` from a fresh checkout.

The [earlier CI result](Verification/RESULT.json) and [initial local build record](Verification/INITIAL_BUILD.json) concern ANNS v0.87.0. The [history guide](history/README.md) covers the original standalone supplement.

## Manuscript checksums

These SHA-256 digests identify the author’s copies of the manuscript files supplied for the formalization cross-check.

| Manuscript file | SHA-256 |
| --- | --- |
| Manuscript PDF | `fc940cd937fc79490bbc845d089f9f0ad3524dff78b179146a3dd915aecdbb06` |
| TeX source archive | `0ed32c313142456f1cada68bf7830323f6dbed50ebd111870149a6f3eadcac02` |

## Funding

The accompanying paper acknowledges support from JSPS KAKENHI Grant Number JP23K03119 and MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses. The ANNS dependency records the origin and license of the shared proof modules in its [source notes](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/UEDA_SOURCES.md) and [third-party notices](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/THIRD_PARTY_NOTICES.md).
