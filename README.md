# Ueda-type linearization for singular curves

This repository contains supplementary Lean 4 code for Takayuki Koike’s preprint *Ueda-type linearization for singular curves* ([arXiv:2612.09133](https://arxiv.org/abs/2612.09133)). The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. In discussions with ChatGPT and Codex, the author also explained how to prove several background results used in the argument. OpenAI Codex generated the Lean code from the completed manuscript and the author’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, the author could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

Theorems 1.1 and 1.2, stated on page 2 of the submitted manuscript, concern a connected compact reduced analytic curve in a non-singular complex surface. **All four final Lean statements retain the geometric and arithmetic hypotheses and require no additional background theorem as an argument.** [How Cartan B and triangulation enter the proofs](#mathematical-inputs) · [Manuscript mapping](MANUSCRIPT_MAPPING.md) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

The four declarations belong to the namespace `Ueda.Manuscript`. After [building the project](#reproducing-the-checks), use this import in [UedaTypeLinearization](LeanProjects/UedaTypeLinearization/).

```lean
import UedaTypeLinearization.ANNS.UedaRiemann

#check Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns
#check Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns
#check Ueda.Manuscript.theorem_1_2_riemann_from_anns
#check Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns
```

| Manuscript | Statement in the paper | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | If the unitary flat normal bundle has finite order $m$, infinite type is equivalent both to the existence of a defining system with locally constant $m$-th roots of unity as transitions and to the existence, on a neighborhood of the curve, of a proper surjective holomorphic map to the disc whose zero divisor is $mC$. The Lean statement also gives the equivalence with a finite flat defining system. | [`theorem_1_1_normalization_foundations_from_anns`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) |
| Theorem 1.2 | If the curve is locally irreducible everywhere and its unitary flat normal bundle is Diophantine for the specified Euclidean Picard metric, infinite type is equivalent to the existence of a defining system with locally constant $U(1)$-valued transitions. | [`theorem_1_2_riemann_from_anns`](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) |

The two `_arbitrary_from_anns` variants give the same equivalences for any chosen unitary flat extension of the normal class.

## Mathematical inputs

Round 85 pins [ANNS v0.57.0](https://github.com/takayuki-koike-math/anns-lean/tree/edf3c31f61e1a49cb22970c746db82ac55ab1f6c) at commit `edf3c31f61e1a49cb22970c746db82ac55ab1f6c` in the [Lake configuration](LeanProjects/UedaTypeLinearization/lakefile.toml). The earlier theorem names remain available with their original arguments.

**Cartan B (A03).** The [Cartan B proof](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaCartan.lean) uses the Oka library in ANNS to prove the full statement required here. Every coherent analytic module sheaf on a Stein open domain in $\mathbb{C}^2$ has vanishing cohomology in every positive degree. This supplies A03 for both theorems.

**Triangulation (A04).** Theorem 1.2 already assumes local irreducibility. Its compact curve is therefore homeomorphic to its normalization, a compact Riemann surface. The [proof for this curve](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/CurveBridge.lean) transports a finite triangulation obtained from [`ANNS.Riemann.compact_riemann_triangulable`](https://github.com/takayuki-koike-math/anns-lean/blob/edf3c31f61e1a49cb22970c746db82ac55ab1f6c/ANNS/Riemann/Triangulation.lean). Neither version of Theorem 1.2 requires triangulation as an input. **The original A04 for all compact reduced analytic curves, including locally reducible ones, remains unproved here.** Theorem 1.1 needs no triangulation.

**Normalization (C12).** The [normalization construction](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Normalization/ProvedNormalization.lean) from Round 84 gives a proper surjective holomorphic map with finite fibres. At a point where the full vanishing ideal is prime, the fibre consists of a single point. [Scope of the construction](FOUNDATIONS_ROUND84_EN.md) · [Mathematical argument, in Japanese](NORMALIZATION_ARGUMENT_JA.md) · [Correspondence between the proof and the code, in Japanese](NORMALIZATION_PROOF_JA.md)

[Machine-readable inventory](ASSUMPTIONS2_STANDARD.json) · [Annotated inventory, in Japanese](ASSUMPTIONS2_STANDARD_JA.md) · [Earlier Ueda estimate statements with A04, in Japanese](UEDA_PROOF_JA.md)

## Reproducing the checks

From the repository root, Python 3.10 or later can verify the recorded SHA-256 hashes without downloading dependencies.

```sh
python3 verify_publication.py --integrity-only
```

For the Lean checks, use Linux or WSL with Git, Python and Elan. The two Lean projects are in sibling directories under `LeanProjects/`. The project pins Lean `4.37.0-rc1` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. In a fresh checkout, run the following commands from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py
```

If the mathlib build cache is unavailable locally, add `--fetch-cache` to the Python command.

The [latest verification record](verification/round85/RESULT.json) documents an incremental build, all four [type comparisons](verification/round85/UedaTypeLinearization_AuditANNSFinal.log) and an [axiom audit of 616 project modules](verification/round85/AuditAllSources85.log). The [final theorem audit](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) compares all four types with their Round 84 counterparts after supplying the proved Cartan B instance and removing the A04 argument from Theorem 1.2. It checks the axioms of each final theorem against `propext`, `Classical.choice` and `Quot.sound`. These checks concern the formal statements. Their correspondence with the manuscript remains a matter for mathematical review. [Recorded verification](PUBLICATION_VERIFICATION_JA.md) · [Detailed reproduction instructions, in Japanese](REVERIFY_JA.md)

## Manuscript checksums

These SHA-256 digests identify the author’s copies of the manuscript files supplied for the formalization cross-check.

| Manuscript file | SHA-256 |
| --- | --- |
| Manuscript PDF | `fc940cd937fc79490bbc845d089f9f0ad3524dff78b179146a3dd915aecdbb06` |
| TeX source archive | `0ed32c313142456f1cada68bf7830323f6dbed50ebd111870149a6f3eadcac02` |

## Funding

The accompanying paper acknowledges support from JSPS KAKENHI Grant Number JP23K03119 and MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
