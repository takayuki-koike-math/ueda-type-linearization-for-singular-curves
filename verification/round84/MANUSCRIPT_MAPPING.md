# Manuscript mapping — Round84

The current module is `UedaTypeLinearization.ManuscriptNormalizationFoundationsAssembly`.

| Manuscript endpoint | Named standard premises | Conclusion retained |
|---|---|---|
| theorem_1_1_normalization_foundations | A03 | Infinite type iff root-of-unity defining system; iff divisor disc map; iff finite flat defining system |
| theorem_1_1_normalization_foundations_arbitrary | A03 | The same three equivalences for the specified arbitrary unitary flat extension |
| theorem_1_2_normalization_foundations | A03, A04 | Infinite type iff finite flat defining system under the ordinary Picard Diophantine hypothesis |
| theorem_1_2_normalization_foundations_arbitrary | A03, A04 | The same equivalence for the specified arbitrary unitary flat extension |

The ambient complex surface, actual reduced analytic curve, compactness,
connectedness, local irreducibility in Theorem 1.2, conormal/normal presentation,
unitarity, finite order or Diophantine condition remain geometric hypotheses.
They are not counted as background theorems. The ordinary Picard group remains
the constructed sheaf-and-gluing model. Transitions are locally constant
U(1)-valued functions on overlaps, including disconnected overlaps.

Compared with Round83, Theorem 1.2 loses exactly the explicit C12 argument.
Its proof supplies `curveNormalizationOneDimensionalConsequences_proved X`.
Theorem 1.1 already needed A03 alone and retains that boundary.
C12 itself has no named standard premise. C10 is unconditional; C13/C18 and
the three Ueda-estimate endpoints use A04 alone.

All earlier source files remain byte-for-byte unchanged. Old theorem names
with explicit C12 arguments are historical entry points, not the current
assumption boundary. See the four printed full types in the audit log.
