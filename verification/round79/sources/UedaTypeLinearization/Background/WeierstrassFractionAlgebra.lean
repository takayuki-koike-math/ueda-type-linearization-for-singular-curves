module
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! The algebraic part of generic simplicity, independent of analytic geometry.
The only ring hypotheses are an integrally closed domain and its characteristic
zero fraction field. No assertion about fibres or analytic estimates is assumed. -/
@[expose] public section
open Polynomial
namespace Ueda.Extension
noncomputable section
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]

theorem monic_factor_lifts_from_fraction_field (p : R[X]) (hp : p.Monic)
    (q : K[X]) (hq : q.Monic) (hd : q ∣ p.map (algebraMap R K)) :
    ∃ g : R[X], g.Monic ∧ g.map (algebraMap R K) = q := by
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp hd
  have he : g.map (algebraMap R K) = q := by simpa [hq.leadingCoeff] using hg
  refine ⟨g, ?_, he⟩
  exact (IsFractionRing.injective R K).monic_map_iff.mpr (he ▸ hq)

theorem monic_square_factor_lifts_from_fraction_field (p : R[X]) (hp : p.Monic)
    (q : K[X]) (hq : q.Monic) (hd : q * q ∣ p.map (algebraMap R K)) :
    ∃ g : R[X], g.Monic ∧ g.map (algebraMap R K) = q ∧ g * g ∣ p := by
  obtain ⟨g, hg, he⟩ := monic_factor_lifts_from_fraction_field p hp q hq
    ((dvd_mul_right q q).trans hd)
  refine ⟨g, hg, he, ?_⟩
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := K) (hg.mul hg)
  simpa only [Polynomial.map_mul, he] using hd

theorem separable_fraction_of_no_monic_square_factor [CharZero K]
    (p : R[X]) (hp : p.Monic)
    (hsq : ∀ g : R[X], g.Monic → g * g ∣ p → g = 1) :
    (p.map (algebraMap R K)).Separable := by
  apply PerfectField.separable_iff_squarefree.mpr
  intro q hq
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero (hp.map _).ne_zero
    ((dvd_mul_right q q).trans hq)
  let qn := q * C q.leadingCoeff⁻¹
  have hmon : qn.Monic := monic_mul_leadingCoeff_inv hq0
  have hd : qn * qn ∣ p.map (algebraMap R K) := by
    have hdiv : qn ∣ q := by
      refine ⟨C q.leadingCoeff, ?_⟩
      dsimp [qn]
      rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0), C_1, mul_one]
    exact (mul_dvd_mul hdiv hdiv).trans hq
  obtain ⟨g, hg, he, hgg⟩ := monic_square_factor_lifts_from_fraction_field p hp qn hmon hd
  have hn : qn = 1 := by rw [hsq g hg hgg, Polynomial.map_one] at he; exact he.symm
  have hunit : IsUnit qn := hn ▸ isUnit_one
  exact isUnit_of_mul_isUnit_left hunit

theorem resultant_ne_zero_of_separable_fraction (p : R[X])
    (hsep : (p.map (algebraMap R K)).Separable) :
    Polynomial.resultant p p.derivative ≠ 0 := by
  have hn := Polynomial.resultant_ne_zero _ _ hsep
  intro hz
  have he := congrArg (algebraMap R K) hz
  rw [map_zero, ← Polynomial.resultant_map_map] at he
  apply hn
  rw [Polynomial.derivative_map]
  simpa only [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K)] using he

end
end Ueda.Extension
