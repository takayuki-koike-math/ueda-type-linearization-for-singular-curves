module
public import UedaTypeLinearization.Background.AnalyticPlaneCoordinates
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Krull dimension two and regularity, proved for actual analytic plane
germs from C02/C04. No dimension, factoriality, or curve hypothesis is used. -/
@[expose] public section
open Set Polynomial
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

@[simp] theorem value_axis (a : AnalyticPlaneGerm) :
    AnalyticCoefficientGerm.value (axis a) = value a := by
  obtain ⟨f, hf, he⟩ := a.property
  change Filter.Germ.value (a.val.compTendsto _ axis_tendsto) = Filter.Germ.value a.val
  rw [← he]; rfl

theorem axis_ker_ne_bot : RingHom.ker axis ≠ ⊥ := by
  intro h
  have hm : secondCoordinate ∈ RingHom.ker axis := axis_secondCoordinate
  rw [h] at hm
  exact secondCoordinate_ne_zero hm

theorem axis_ker_lt_maximal : RingHom.ker axis < IsLocalRing.maximalIdeal AnalyticPlaneGerm := by
  refine lt_of_le_of_ne ?_ ?_
  · intro a ha
    apply (mem_maximal_iff a).mpr
    have he : axis a = 0 := ha
    rw [← value_axis a, he, map_zero]
  · intro he
    have hx : firstCoordinate ∈ RingHom.ker axis := by
      rw [he]; exact (mem_maximal_iff _).mpr value_firstCoordinate
    have hz : axis firstCoordinate = 0 := hx
    rw [axis_firstCoordinate] at hz
    exact AnalyticCoefficientGerm.parameter_ne_zero hz

theorem two_le_ringKrullDim : (2 : WithBot ℕ∞) ≤ ringKrullDim AnalyticPlaneGerm := by
  let p0 : PrimeSpectrum AnalyticPlaneGerm := ⟨⊥, inferInstance⟩
  let p1 : PrimeSpectrum AnalyticPlaneGerm := ⟨RingHom.ker axis, RingHom.ker_isPrime axis⟩
  let pm : PrimeSpectrum AnalyticPlaneGerm := ⟨IsLocalRing.maximalIdeal _, inferInstance⟩
  have h01 : p0 < p1 := show (⊥ : Ideal AnalyticPlaneGerm) < RingHom.ker axis from
    bot_lt_iff_ne_bot.mpr axis_ker_ne_bot
  have h1m : p1 < pm := axis_ker_lt_maximal
  let pair := (RelSeries.singleton {p : PrimeSpectrum AnalyticPlaneGerm × PrimeSpectrum AnalyticPlaneGerm | p.1 < p.2} p0).snoc p1
    (by simpa using h01)
  let chain := pair.snoc pm (by simpa [pair] using h1m)
  change (2 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum AnalyticPlaneGerm)
  exact le_iSup_of_le chain (by simp [chain, pair])

theorem ringKrullDim_eq_two (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) : ringKrullDim AnalyticPlaneGerm = 2 := by
  letI := analyticPlane_noetherian hPrep hAnalytic
  apply le_antisymm _ two_le_ringKrullDim
  have hm : (IsLocalRing.maximalIdeal AnalyticPlaneGerm).spanFinrank ≤ 2 := by
    rw [maximalIdeal_eq_span_coordinates hAnalytic]
    have hne : firstCoordinate ≠ secondCoordinate := by
      intro h
      have he := congrArg axis h
      simp only [axis_firstCoordinate, axis_secondCoordinate] at he
      exact AnalyticCoefficientGerm.parameter_ne_zero he
    simpa only [Set.ncard_pair hne] using
      (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton secondCoordinate).insert firstCoordinate))
  exact (ringKrullDim_le_spanFinrank_maximalIdeal AnalyticPlaneGerm).trans
    (by exact_mod_cast hm)

theorem analyticPlane_regularLocal (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) : IsRegularLocalRing AnalyticPlaneGerm := by
  letI := analyticPlane_noetherian hPrep hAnalytic
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [ringKrullDim_eq_two hPrep hAnalytic]
  have hm : (IsLocalRing.maximalIdeal AnalyticPlaneGerm).spanFinrank ≤ 2 := by
    rw [maximalIdeal_eq_span_coordinates hAnalytic]
    have hne : firstCoordinate ≠ secondCoordinate := by
      intro h
      have he := congrArg axis h
      simp only [axis_firstCoordinate, axis_secondCoordinate] at he
      exact AnalyticCoefficientGerm.parameter_ne_zero he
    simpa only [Set.ncard_pair hne] using
      (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_singleton secondCoordinate).insert firstCoordinate))
  exact_mod_cast hm

end
end Ueda.Extension.AnalyticPlaneGerm
