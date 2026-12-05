module
public import UedaTypeLinearization.Background.AnalyticGermIntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-! The actual one-variable convergent coefficient germ ring is a PID and a
DVR, hence Noetherian. This is NOT yet Noetherianity of the two-variable
surface point ring. No external background proposition is used. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticCoefficientGerm
noncomputable section

theorem ideal_eq_span_parameter_pow (I : Ideal AnalyticCoefficientGerm) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = Ideal.span {parameter ^ n} := by
  classical
  obtain ⟨a, haI, ha⟩ := I.ne_bot_iff.mp hI
  have ex : ∃ n : ℕ, parameter ^ n ∈ I := by
    obtain ⟨n, u, he⟩ := exists_parameter_pow_mul_unit a ha
    refine ⟨n, ?_⟩
    rw [he] at haI
    simpa only [Units.mul_inv_cancel_right] using I.mul_mem_right (↑u⁻¹) haI
  refine ⟨Nat.find ex, le_antisymm ?_ ?_⟩
  · intro a haI
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, u, he⟩ := exists_parameter_pow_mul_unit a ha
    rw [he] at haI ⊢
    have hn : parameter ^ n ∈ I := by
      simpa only [Units.mul_inv_cancel_right] using I.mul_mem_right (↑u⁻¹) haI
    apply Ideal.mem_span_singleton.mpr
    exact (pow_dvd_pow parameter (Nat.find_min' ex hn)).trans (dvd_mul_right _ _)
  · apply Ideal.span_le.mpr
    intro x hx
    rcases hx with rfl
    exact Nat.find_spec ex

instance analyticCoefficientPrincipalIdealRing : IsPrincipalIdealRing AnalyticCoefficientGerm where
  principal I := by
    by_cases hI : I = ⊥
    · subst I; infer_instance
    obtain ⟨n, he⟩ := ideal_eq_span_parameter_pow I hI
    rw [he]
    infer_instance

instance analyticCoefficientNoetherian : IsNoetherianRing AnalyticCoefficientGerm := inferInstance

instance analyticCoefficientUniqueFactorization : UniqueFactorizationMonoid AnalyticCoefficientGerm :=
  inferInstance

theorem parameter_ne_zero : parameter ≠ 0 := by
  intro h
  have he : (id : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  have hd := he.deriv_eq
  simpa using hd

theorem parameter_not_isUnit : ¬ IsUnit parameter := by
  rw [isUnit_iff_value_ne_zero]
  simp [parameter]

instance analyticCoefficientDiscreteValuationRing : IsDiscreteValuationRing AnalyticCoefficientGerm where
  not_a_field' := by
    intro h
    have hm : parameter ∈ IsLocalRing.maximalIdeal AnalyticCoefficientGerm := parameter_not_isUnit
    rw [h] at hm
    exact parameter_ne_zero hm

theorem coefficient_polynomial_noetherian : IsNoetherianRing AnalyticCoefficientGerm[X] :=
  inferInstance

theorem coefficient_polynomial_uniqueFactorization :
    UniqueFactorizationMonoid AnalyticCoefficientGerm[X] := inferInstance

end
end Ueda.Extension.AnalyticCoefficientGerm
