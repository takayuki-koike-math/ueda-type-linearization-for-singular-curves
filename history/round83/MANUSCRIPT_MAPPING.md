# Manuscript mapping — Round83

The new file is `LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptParametrizationFoundationsAssembly.lean`.

| Endpoint | Named standard inputs | Conclusion retained |
|---|---|---|
| `theorem_1_1_parametrization_foundations` | A03 | Infinite type iff finite root-of-unity system; iff divisor disc map; iff finite flat defining system |
| `theorem_1_1_parametrization_foundations_arbitrary` | A03 | Same equivalences for any chosen flat extension |
| `theorem_1_2_parametrization_foundations` | A03, C12, A04 | Under the unchanged connectedness, local irreducibility and ordinary Diophantine hypotheses, infinite type iff finite flat defining system |
| `theorem_1_2_parametrization_foundations_arbitrary` | A03, C12, A04 | Same equivalence for any chosen flat extension |

The analytic record `SurfaceCartanCore` is unchanged and contains only `cartanB`.
The normal/conormal module presentation, ordinary Picard group, finite-order
condition, invariant Euclidean metric and Diophantine meaning are unchanged.
Transitions remain U(1)-valued locally constant functions on overlaps.
The theorem statements are not reformulated with stronger geometric hypotheses.

Theorem 1.1 now calls the original foundations theorem with the newly proved
C10. Theorem 1.2 still uses normalization for its Riemann-surface estimate
construction, while C13/C18 now use A04 alone. Full C12 is not claimed.
Older theorem entry points are preserved with their historical premises.
