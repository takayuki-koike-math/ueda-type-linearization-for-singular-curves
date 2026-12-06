# Ueda-type linearization for singular curves

This repository contains supplementary Lean 4 code for Takayuki Koike’s preprint *Ueda-type linearization for singular curves*. The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. In discussions with ChatGPT and Codex, the author also explained how to prove several background results used in the argument. OpenAI Codex generated the Lean code from the completed manuscript and the author’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, the author could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

Theorems 1.1 and 1.2 appear on page 2 of the submitted manuscript. Both concern a connected compact reduced curve in a non-singular complex surface. The following table gives the corresponding declarations in the Round 79 code. All four declarations belong to the namespace `Ueda.Manuscript`. [Read the theorem statements in Lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptPreparationFoundationsAssembly.lean).

| Manuscript | Statement in the paper | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | If the normal bundle has finite order $m$, infinite type is equivalent both to the existence of a defining system with locally constant $m$-th roots of unity as transitions and to the existence, on a neighborhood of the curve, of a proper surjective holomorphic map to the disc whose zero divisor is $mC$. | `theorem_1_1_preparation_foundations` |
| Theorem 1.2 | If the curve is locally irreducible everywhere and its unitary flat normal bundle is Diophantine, infinite type is equivalent to the existence of a defining system with locally constant $U(1)$-valued transitions. | `theorem_1_2_preparation_foundations` |

The variants `theorem_1_1_preparation_foundations_arbitrary` and `theorem_1_2_preparation_foundations_arbitrary` state the equivalences for any chosen flat extension of the normal class.

## Mathematical inputs

**Theorem 1.1 uses four explicit classical inputs. Theorem 1.2 uses those four plus triangulation, for a total of five distinct inputs across the two theorems.** These are the background results supplied in addition to each theorem’s geometric hypotheses.

| ID | Mathematical content used | Theorems |
| --- | --- | --- |
| C04 | Analyticity of holomorphic functions on open subsets of $\mathbb{C}^2$. | 1.1 and 1.2 |
| C12 | Finite normalization of a reduced complex curve by a Riemann surface, with the points over each point of the curve corresponding to its local branches. | 1.1 and 1.2 |
| A02 | Coherence of the ideal sheaf of holomorphic functions vanishing on a closed analytic subset of a complex surface (Oka’s second coherence theorem). | 1.1 and 1.2 |
| A03 | Vanishing of the positive-degree cohomology of every coherent analytic sheaf on a Stein domain in $\mathbb{C}^2$ (Cartan’s theorem B). | 1.1 and 1.2 |
| A04 | A compact complex analytic curve is homeomorphic to the geometric realization of a finite simplicial complex (Łojasiewicz’s triangulation theorem, compact curve case). | 1.2 |

The Lean code derives the Ueda-type uniform estimate internally. From C04 it also proves the two-variable Weierstrass preparation theorem and unique factorization in the local ring of holomorphic germs at a point of a smooth complex surface. This last result supplies the factoriality needed in the paper. [Weierstrass preparation](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Preparation/PlanePreparationDerived.lean) · [Unique factorization for surface germs](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Preparation/SurfaceFactorial.lean) · [Guide to the proofs](FOUNDATIONS_ROUND79_EN.md) · [Proof of the Ueda estimate, in Japanese](UEDA_PROOF_JA.md).

The theorem statements take the listed inputs through explicit parameters and structures. The inventory gives their Lean declarations, scope and references. [Machine-readable inventory](ASSUMPTIONS5_STANDARD.json) · [Annotated inventory, in Japanese](ASSUMPTIONS5_STANDARD_JA.md).

## Reproducing the checks

From the repository root, Python 3.10 or later can verify the recorded SHA-256 hashes without downloading dependencies.

```sh
python3 verify_publication.py --integrity-only
```

For the Lean checks, use Linux or WSL with Git, Python and Elan. The two Lean projects are in sibling directories under `LeanProjects/`. The project pins Lean `4.37.0-rc1` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. In a fresh checkout, run the following commands from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --require-clean
```

If the mathlib build cache is unavailable locally, add `--fetch-cache` to the Python command.

In the recorded verification, both Lean projects started with empty build caches. All 499 library modules were built, 11 top-level checks and six Round 79 checks passed, and the axiom audit covered 11,710 declarations, including 244 new ones. The audit found only `propext`, `Classical.choice` and `Quot.sound` among Lean’s global axioms. The run used the pinned Lean compiler and cached external dependencies, including mathlib. [Recorded verification](PUBLICATION_VERIFICATION_JA.md) · [Driver results](verification/publication_driver/driver/RESULT.json) · [Detailed reproduction instructions, in Japanese](REVERIFY_JA.md).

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
