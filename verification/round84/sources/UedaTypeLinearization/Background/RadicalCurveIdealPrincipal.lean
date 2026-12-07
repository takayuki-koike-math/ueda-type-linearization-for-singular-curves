module
public import UedaTypeLinearization.Background.SurfacePointDimension
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Field

/-! Pure local algebra: a radical ideal with one-dimensional quotient in
a two-dimensional Noetherian local UFD is principal. Factoriality of regular
local rings is separately named as a standard algebra input; it is not hidden
in an analytic-curve interface. -/
@[expose] public section
open Set
namespace Ueda
noncomputable section

theorem principal_inf_of_gcd {R : Type*} [CommRing R] [GCDMonoid R]
    (I J : Ideal R) (hI : I.IsPrincipal) (hJ : J.IsPrincipal) : (I ⊓ J).IsPrincipal := by
  obtain ⟨f, hf⟩ := hI
  obtain ⟨g, hg⟩ := hJ
  refine ⟨lcm f g, ?_⟩
  rw [hf, hg]
  ext a
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton, lcm_dvd_iff]

theorem principal_sInf_of_finite {R : Type*} [CommRing R] [GCDMonoid R]
    {S : Set (Ideal R)} (hS : S.Finite) (h : ∀ I ∈ S, I.IsPrincipal) :
    (sInf S).IsPrincipal := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp only [sInf_empty]; infer_instance
  | @insert I S hIS hS ih =>
    rw [sInf_insert]
    exact principal_inf_of_gcd I _ (h I (mem_insert I S)) (ih (fun J hJ => h J (mem_insert_of_mem I hJ)))

theorem radical_curve_ideal_isPrincipal {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] [UniqueFactorizationMonoid R]
    (hDim : ringKrullDim R = 2) (I : Ideal R) (hRad : I.IsRadical)
    (hQuot : ringKrullDim (R ⧸ I) = 1) : I.IsPrincipal := by
  letI : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  have hI0 : I ≠ ⊥ := by
    intro he
    rw [he, (RingEquiv.quotientBot R).ringKrullDim, hDim] at hQuot
    norm_num at hQuot
  have hpprincipal : ∀ p ∈ I.minimalPrimes, p.IsPrincipal := by
    intro p hp
    letI : p.IsPrime := hp.isPrime
    have hp0 : p ≠ ⊥ := fun he => hI0 (le_antisymm (hp.le.trans_eq he) bot_le)
    have hpmax : ¬ p.IsMaximal := by
      intro hmax
      have hsingle : I.minimalPrimes = {p} := by
        ext q
        constructor
        · intro hq
          have hqp : q ≤ p := by
            rw [IsLocalRing.eq_maximalIdeal hmax]
            exact IsLocalRing.le_maximalIdeal hq.isPrime.ne_top
          have hpq : p ≤ q := hp.2 ⟨hq.isPrime, hq.le⟩ hqp
          exact mem_singleton_iff.mpr (le_antisymm hqp hpq)
        · rintro rfl; exact hp
      have hIp : I = p := by
        calc
          I = I.radical := (Ideal.radical_eq_iff.mpr hRad).symm
          _ = sInf I.minimalPrimes := I.sInf_minimalPrimes.symm
          _ = p := by rw [hsingle, sInf_singleton]
      letI : I.IsMaximal := hIp.symm ▸ hmax
      letI : Field (R ⧸ I) := Ideal.Quotient.field I
      have hz : ringKrullDim (R ⧸ I) = 0 := ringKrullDim_eq_zero_of_isField (Field.toIsField _)
      rw [hz] at hQuot
      norm_num at hQuot
    have hpm : p < IsLocalRing.maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.isPrime.ne_top)
        (fun he => hpmax (he ▸ inferInstance))
    have hm : (IsLocalRing.maximalIdeal R).height = 2 := by
      exact WithBot.coe_injective
        ((IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).trans hDim)
    have hphlt : p.height < 2 := by
      have h := Ideal.height_strict_mono_of_isPrime_of_isPrime hpm
      rwa [hm] at h
    have hple : p.height ≤ 1 := (ENat.lt_add_one_iff (by simp)).mp hphlt
    have hpge : 1 ≤ p.height := by
      exact Order.one_le_iff_ne_zero.mpr (fun h => hp0 (Ideal.height_eq_zero_iff_eq_bot.mp h))
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hple hpge)
  have h := principal_sInf_of_finite I.finite_minimalPrimes_of_isNoetherianRing hpprincipal
  rwa [I.sInf_minimalPrimes, Ideal.radical_eq_iff.mpr hRad] at h

namespace Background
/-- Standard commutative algebra, Stacks Project Tag 0AG0.
This contains no analytic sets, local generators, or neighborhood assertion. -/
def RegularLocalFactoriality : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsRegularLocalRing R], UniqueFactorizationMonoid R
end Background

end
end Ueda
