# Round84 — global curve normalization and C12-free manuscript endpoints

The 20 new modules (220 declarations) prove the **entire unchanged C12
contract** for reduced analytic curves in nonsingular complex surfaces.
Starting with the previously proved convergent branch parametrizations, the
construction removes duplicate branches, relates a prime full vanishing ideal
to a single branch, and glues a Hausdorff Riemann surface. Its map to the actual
curve is holomorphic, proper, surjective, and has finite fibres.

No replacement normalization premise or other new standard input was added.
The latest Theorem 1.1 endpoints use **A03 (Cartan B)** only. The latest Theorem
1.2 endpoints use **A03 and A04 (Łojasiewicz triangulation)** only. The independent
Ueda estimate remains proved; its named input is A04. The full library has 610
modules and 12,845 declarations. Earlier endpoints with more premises remain
as historical, unchanged sources.

The exact proved proposition is `Ueda.Background.ReducedCurveNormalization`,
also in its equivalent `CurveNormalizationOneDimensionalConsequences` form.
This is the finite Riemann-surface normalization contract used by this project.
It does not assert a general higher-dimensional normalization theorem, a
universal integral-closure property, or a classification of all minimal primes.
The actual prime-stalk implication required by C12 is proved.

Read the [input inventory](ASSUMPTIONS2_STANDARD_JA.md), [normalization proof](NORMALIZATION_PROOF_JA.md),
[manuscript mapping](MANUSCRIPT_MAPPING.md), [verification record](../../PUBLICATION_VERIFICATION_JA.md) and [reproduction instructions](REVERIFY_JA.md).
The [four current endpoints](../../LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean) are in the main Lean project.
The actual ordinary Picard model, conormal frames, arbitrary flat extension,
and locally constant U(1)-valued transitions keep their previous meanings.

Round83 and all earlier sealed sources and distributions are preserved.
Allowed logical axioms are propext, Classical.choice, and Quot.sound, distinct
from the two explicit named mathematical premises.
