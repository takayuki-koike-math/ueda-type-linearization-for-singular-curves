# Finite normalization and background results in Round 84

This note describes the [Round 84 statements](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean). The [Round 85 statements](MANUSCRIPT_MAPPING.md) supply Cartan B from ANNS and use the normalization below to remove the triangulation argument. The full A04 for curves with several local branches remains unproved here.

The earlier Theorem 1.1 took A03 (Cartan’s theorem B on Stein domains
in C²). The earlier Theorem 1.2 also took A04 (finite triangulation of
compact complex analytic curves). The Ueda estimate in that version
took A04 alone.

The Round 84 proof establishes the full original statement of C12.
It introduces no further normalization assumption. Finite convergent branch maps are deduplicated by
their images. Orbit products provide analytic equations separating branches.
Primeness of the actual full vanishing ideal forces a single branch. Local
discs glue to a Hausdorff Riemann surface with a proper finite surjection to
the curve, holomorphic into the ambient surface. Transition holomorphy follows
from continuity and holomorphy of a positive integral power, including zeros.

This proves the project's full finite Riemann-normalization contract in a
complex surface. No higher-dimensional normalization, universal integral-
closure characterization, or all-minimal-primes correspondence is asserted.
No new standard premise, project axiom, or independent Ueda estimate is added.
The expected global logical axioms are propext, Classical.choice, Quot.sound.
