# Ueda-type linearization for singular curves

This repository contains supplementary Lean 4 code for Takayuki Koike’s preprint *Ueda-type linearization for singular curves*. The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. In discussions with ChatGPT and Codex, the author also explained how to prove several background results used in the argument. OpenAI Codex generated the Lean code from the completed manuscript and the author’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, the author could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

Theorems 1.1 and 1.2 appear on page 2 of the submitted manuscript. Both concern a connected compact reduced curve in a non-singular complex surface. The following table gives the corresponding declarations in the Round 70 code. All four declarations belong to the namespace `Ueda.Manuscript`. [Read the theorem statements in Lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNoetherianFoundationsAssembly.lean).

| Manuscript | Statement in the paper | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | If the normal bundle has finite order $m$, infinite type is equivalent both to the existence of a defining system with locally constant $m$-th roots of unity as transitions and to the existence, on a neighborhood of the curve, of a proper surjective holomorphic map to the disc whose zero divisor is $mC$. | `theorem_1_1_noetherian_foundations` |
| Theorem 1.2 | If the curve is locally irreducible everywhere and its unitary flat normal bundle is Diophantine, infinite type is equivalent to the existence of a defining system with locally constant $U(1)$-valued transitions. | `theorem_1_2_noetherian_foundations` |

The variants `theorem_1_1_noetherian_foundations_arbitrary` and `theorem_1_2_noetherian_foundations_arbitrary` state the equivalences for any chosen flat extension of the normal class.

## Mathematical inputs

The formalization uses **twelve explicit classical background inputs** across its theorem statements. The Lean code derives the Ueda-type uniform estimate internally. It also derives Noetherianity of the local ring of holomorphic germs on the surface from two of the listed inputs, Weierstrass preparation (C02) and analyticity of holomorphic functions (C04). [Proof of the Noetherianity result](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/SurfaceGermNoetherian.lean) · [Proof of the Ueda estimate, in Japanese](UEDA_PROOF_JA.md).

<details>
<summary>The twelve background inputs</summary>

| ID | Mathematical content used |
| --- | --- |
| C01 | Holomorphic extension from an analytic zero set in a polydisc to the polydisc. |
| C02 | Weierstrass preparation in two variables after a linear change of coordinates. |
| C04 | Analyticity of holomorphic functions on open sets. |
| C06 | Local generation of the full vanishing ideal of a reduced curve on a smooth complex surface by one holomorphic function. |
| C12 | Finite normalization of a reduced curve and the description of its local branches by points of the normalizing Riemann surface. |
| C13 | The local Euclidean geometry of unitary character groups on a compact reduced curve and of the subgroups represented on a fixed finite cover. |
| C14 | The corresponding metric description for a finite disc cover of a compact Riemann surface. |
| C15 | Local linearity of continuous homomorphisms of compact abelian Lie groups in exponential coordinates. |
| C16 | Extension of a locally constant unitary cocycle from a compact center to a neighborhood after refinement. |
| C17 | The Picard group of line bundles, tensor products and gluing by unitary cocycles. |
| C18 | A finite cover representing all unitary local systems, with the topology and Euclidean metric of the unitary Picard group. |
| D01 | Krull dimension two for the holomorphic local ring of a smooth complex surface. |

The inventory includes the Lean declarations, source locations and references. [Machine-readable inventory](ASSUMPTIONS12.json) · [Annotated inventory, in Japanese](ASSUMPTIONS12_JA.md).

</details>

The theorem statements take these inputs through explicit parameters and structures. The separate audit of Lean’s global axioms recorded only `propext`, `Classical.choice` and `Quot.sound`.

## Reproducing the checks

From the repository root, Python 3.10 or later can verify the recorded SHA-256 hashes without downloading dependencies.

```sh
python3 verify_publication.py --integrity-only
```

For the Lean checks, use Linux or WSL with Git, Python and Elan. The two Lean projects are in sibling directories under `LeanProjects/`. The project pins Lean `4.37.0-rc1` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. In a fresh checkout, run the following commands from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --fetch-cache --require-clean
```

The recorded verification covered 378 library modules, 11 top-level checks and an axiom audit of 9,779 declarations. The five new modules were built with their own compiled artifacts removed. The full verification run reused existing build caches. [Recorded results](verification/publication_driver/README_JA.md) · [Five-module build and audit](verification/round70/VERIFICATION_JA.md) · [Detailed reproduction instructions, in Japanese](REVERIFY_JA.md).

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
