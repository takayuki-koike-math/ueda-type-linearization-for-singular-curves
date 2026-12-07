module
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra

/-! The algebraic point/curve dichotomy in a two-dimensional local UFD.
This is explicitly a statement about stalk ideals. Uniform generation of
analytic ideal sheaves requires a further neighbourhood argument. -/
@[expose] public section
open Set
namespace Ueda.Oka
noncomputable section

theorem radical_ideal_principal_or_maximal {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [UniqueFactorizationMonoid R]
    (hDim : ringKrullDim R = 2) (I : Ideal R) (hRad : I.IsRadical) :
    I.IsPrincipal ∨ I = IsLocalRing.maximalIdeal R := by
  classical
  by_cases hmax : I = IsLocalRing.maximalIdeal R
  · exact Or.inr hmax
  left
  by_cases hI0 : I = ⊥
  · subst I; infer_instance
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  have hpprincipal : ∀ p ∈ I.minimalPrimes, p.IsPrincipal := by
    intro p hp
    letI : p.IsPrime := hp.isPrime
    have hp0 : p ≠ ⊥ := fun he => hI0 (le_antisymm (hp.le.trans_eq he) bot_le)
    have hpmax : ¬ p.IsMaximal := by
      intro hpm
      have hsingle : I.minimalPrimes = {p} := by
        ext q
        constructor
        · intro hq
          have hqp : q ≤ p := by
            rw [IsLocalRing.eq_maximalIdeal hpm]
            exact IsLocalRing.le_maximalIdeal hq.isPrime.ne_top
          exact mem_singleton_iff.mpr (le_antisymm hqp (hp.2 ⟨hq.isPrime, hq.le⟩ hqp))
        · rintro rfl; exact hp
      apply hmax
      calc
        I = I.radical := (Ideal.radical_eq_iff.mpr hRad).symm
        _ = sInf I.minimalPrimes := I.sInf_minimalPrimes.symm
        _ = p := by rw [hsingle, sInf_singleton]
        _ = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hpm
    have hpm : p < IsLocalRing.maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.isPrime.ne_top)
        (fun he => hpmax (he ▸ inferInstance))
    have hm : (IsLocalRing.maximalIdeal R).height = 2 :=
      WithBot.coe_injective ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).trans hDim)
    have hphlt : p.height < 2 := by
      have h := Ideal.height_strict_mono_of_isPrime_of_isPrime hpm
      rwa [hm] at h
    have hple : p.height ≤ 1 := (ENat.lt_add_one_iff (by simp)).mp hphlt
    have hpge : 1 ≤ p.height :=
      Order.one_le_iff_ne_zero.mpr (fun h => hp0 (Ideal.height_eq_zero_iff_eq_bot.mp h))
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hple hpge)
  have h := principal_sInf_of_finite I.finite_minimalPrimes_of_isNoetherianRing hpprincipal
  rwa [I.sInf_minimalPrimes, Ideal.radical_eq_iff.mpr hRad] at h

theorem plane_radical_ideal_principal_or_point
    (I : Ideal Extension.AnalyticPlaneGerm) (hI : I.IsRadical) :
    I.IsPrincipal ∨ I = Ideal.span
      {Extension.AnalyticPlaneGerm.firstCoordinate, Extension.AnalyticPlaneGerm.secondCoordinate} := by
  letI := Background.analyticPlane_uniqueFactorization_unconditional
  letI := Extension.AnalyticPlaneGerm.analyticPlane_noetherian
    Background.planeWeierstrassPreparation_unconditional Background.planeHolomorphicAnalytic_proved
  rcases radical_ideal_principal_or_maximal
    (Extension.AnalyticPlaneGerm.ringKrullDim_eq_two
      Background.planeWeierstrassPreparation_unconditional Background.planeHolomorphicAnalytic_proved)
    I hI with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (Extension.AnalyticPlaneGerm.maximalIdeal_eq_span_coordinates
      Background.planeHolomorphicAnalytic_proved))

end
end Ueda.Oka
