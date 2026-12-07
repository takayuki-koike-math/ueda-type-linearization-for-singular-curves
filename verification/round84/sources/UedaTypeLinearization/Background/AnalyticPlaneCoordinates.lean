module
public import UedaTypeLinearization.Background.SurfaceGermNoetherian
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Coordinate algebra of actual two-variable convergent function germs.
The identity principle proves the domain property. Cauchy division by Y
proves generation of the maximal ideal by the two coordinates. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Extension.AnalyticPlaneGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false

instance : Nontrivial AnalyticPlaneGerm := value.domain_nontrivial

instance : NoZeroDivisors AnalyticPlaneGerm where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    have hfg : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f z * g z = 0 := by
      apply Germ.coe_eq.mp
      change (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * (g : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = 0
      rw [he, hge]
      exact congrArg Subtype.val hab
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and hfg))
    obtain ⟨z, hz, hfn⟩ : ∃ z ∈ ball (0 : ℂ × ℂ) r, f z ≠ 0 := by
      by_contra! h
      apply ha
      apply Subtype.ext
      rw [← he]
      exact Germ.coe_eq.mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) h)
    have hgz : g =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz, (hball z hz).1.continuousAt.eventually_ne hfn] with w hw hfw
      exact (mul_eq_zero.mp (hball w hw).2.2).resolve_left hfw
    have hzero := (show AnalyticOnNhd ℂ g (ball (0 : ℂ × ℂ) r) from
      fun w hw => (hball w hw).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ × ℂ) r).isPreconnected hz hgz
    apply Subtype.ext
    rw [← hge]
    exact Germ.coe_eq.mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) hzero)

instance : IsDomain AnalyticPlaneGerm := NoZeroDivisors.to_isDomain _

theorem isUnit_iff_value_ne_zero (a : AnalyticPlaneGerm) : IsUnit a ↔ value a ≠ 0 :=
  ⟨fun h => (h.map value).ne_zero, isUnit_of_value_ne_zero a⟩

instance : IsLocalRing AnalyticPlaneGerm := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : value a = 0
  · right; apply isUnit_of_value_ne_zero
    simp only [map_sub, map_one, h, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · exact Or.inl (isUnit_of_value_ne_zero a h)

theorem mem_maximal_iff (a : AnalyticPlaneGerm) :
    a ∈ IsLocalRing.maximalIdeal AnalyticPlaneGerm ↔ value a = 0 := by
  change ¬ IsUnit a ↔ _
  rw [isUnit_iff_value_ne_zero, not_not]

def coefficient : AnalyticCoefficientGerm →+* AnalyticPlaneGerm := polynomial.comp Polynomial.C

theorem coefficient_val (a : AnalyticCoefficientGerm) :
    (coefficient a).val = a.val.compTendsto Prod.fst
      (show Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) from continuous_fst.continuousAt) := by
  change AnalyticCoefficientGerm.planePolynomial (C a) = _
  simp only [AnalyticCoefficientGerm.planePolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

@[simp] theorem value_coefficient (a : AnalyticCoefficientGerm) :
    value (coefficient a) = AnalyticCoefficientGerm.value a := by
  change Germ.value (AnalyticCoefficientGerm.planePolynomial (C a)) = _
  rw [AnalyticCoefficientGerm.planePolynomial_value]
  simp

def firstCoordinate : AnalyticPlaneGerm := coefficient AnalyticCoefficientGerm.parameter
def secondCoordinate : AnalyticPlaneGerm := ofFun Prod.snd analyticAt_snd

@[simp] theorem value_firstCoordinate : value firstCoordinate = 0 := by
  simp only [firstCoordinate, value_coefficient]
  rfl

@[simp] theorem value_secondCoordinate : value secondCoordinate = 0 := rfl

theorem axis_tendsto : Tendsto (fun z : ℂ => (z, (0 : ℂ))) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
  (continuous_id.prodMk continuous_const).continuousAt

def axis : AnalyticPlaneGerm →+* AnalyticCoefficientGerm where
  toFun a := ⟨a.val.compTendsto (fun z : ℂ => (z, (0 : ℂ))) axis_tendsto, by
    obtain ⟨f, hf, he⟩ := a.property
    refine ⟨fun z => f (z, 0), hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl, ?_⟩
    rw [← he]; rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val + b.val).compTendsto _ axis_tendsto =
      a.val.compTendsto _ axis_tendsto + b.val.compTendsto _ axis_tendsto
    rw [← he, ← hge]; rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val * b.val).compTendsto _ axis_tendsto =
      a.val.compTendsto _ axis_tendsto * b.val.compTendsto _ axis_tendsto
    rw [← he, ← hge]; rfl

@[simp] theorem axis_coefficient (a : AnalyticCoefficientGerm) : axis (coefficient a) = a := by
  apply Subtype.ext
  change (coefficient a).val.compTendsto _ axis_tendsto = a.val
  rw [coefficient_val]
  obtain ⟨f, hf, he⟩ := a.property
  rw [← he]; rfl

@[simp] theorem axis_secondCoordinate : axis secondCoordinate = 0 := rfl
@[simp] theorem axis_firstCoordinate : axis firstCoordinate = AnalyticCoefficientGerm.parameter :=
  axis_coefficient _

theorem secondCoordinate_ne_zero : secondCoordinate ≠ 0 := by
  intro h
  have he : (fun z : ℂ × ℂ => z.2) =ᶠ[𝓝 0] (fun _ => 0) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  have ht : Tendsto (fun z : ℂ => ((0 : ℂ), z)) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he' : (id : ℂ → ℂ) =ᶠ[𝓝 0] (fun _ => 0) := he.comp_tendsto ht
  have hd := he'.deriv_eq
  simpa using hd

theorem parameter_dvd_of_value_zero (a : AnalyticCoefficientGerm)
    (ha : AnalyticCoefficientGerm.value a = 0) : AnalyticCoefficientGerm.parameter ∣ a := by
  by_cases hz : a = 0
  · rw [hz]; exact dvd_zero _
  obtain ⟨n, u, he⟩ := AnalyticCoefficientGerm.exists_parameter_pow_mul_unit a hz
  have hn : 0 < n := by
    by_contra! hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [hn0, pow_zero, one_mul] at he
    exact (AnalyticCoefficientGerm.isUnit_iff_value_ne_zero a).mp (he ▸ u.isUnit) ha
  rw [he]
  exact (dvd_pow_self _ (Nat.ne_zero_of_lt hn)).trans (dvd_mul_right _ _)

theorem coordinate_division (hAnalytic : Background.PlaneHolomorphicAnalytic)
    (a : AnalyticPlaneGerm) :
    ∃ r : AnalyticCoefficientGerm, ∃ q : AnalyticPlaneGerm,
      a = coefficient r + secondCoordinate * q := by
  let c : ℂ → ℕ → ℂ := fun _ n => if n = 1 then 1 else 0
  have hc : ∀ i < 1 + 1, AnalyticOnNhd ℂ (fun x => c x i) (ball 0 1) := by
    intro i hi; exact analyticOnNhd_const
  have ht : ∀ x ∈ ball (0 : ℂ) 1, c x 1 = 1 := by intros; simp [c]
  have hl : ∀ i < 1, c 0 i = 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    simp [c, hi0]
  obtain ⟨r, hr, q, hq, he⟩ := prepared_polynomial_divides_every_germ hAnalytic c 1 1
    zero_lt_one hc ht hl a.representative a.representative_analytic
  have hr0 : r = C (r.coeff 0) := Polynomial.eq_C_of_degree_le_zero (by
    apply (Polynomial.degree_le_iff_coeff_zero r 0).mpr
    intro n hn
    apply Polynomial.coeff_eq_zero_of_degree_lt
    have hn0 : 0 < n := by exact_mod_cast hn
    exact hr.trans_le (by exact_mod_cast (Nat.succ_le_iff.mpr hn0)))
  refine ⟨r.coeff 0, ofFun q hq, ?_⟩
  apply Subtype.ext
  change a.val = AnalyticCoefficientGerm.planePolynomial (C (r.coeff 0)) +
    ((fun z : ℂ × ℂ => z.2) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * (q : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)
  rw [← a.representative_germ]
  rw [hr0] at he
  simpa only [coefficientPolynomial, c, ↓reduceIte, Nat.reduceEqDiff, zero_add, C_0, C_1,
    mul_one, one_mul, eval_X, pow_one, zero_mul, add_zero] using he

theorem maximalIdeal_eq_span_coordinates (hAnalytic : Background.PlaneHolomorphicAnalytic) :
    IsLocalRing.maximalIdeal AnalyticPlaneGerm = Ideal.span {firstCoordinate, secondCoordinate} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨r, q, he⟩ := coordinate_division hAnalytic a
    have hr : AnalyticCoefficientGerm.value r = 0 := by
      have h := congrArg value he
      simpa only [map_add, map_mul, value_coefficient, value_secondCoordinate, zero_mul, add_zero,
        (mem_maximal_iff a).mp ha] using h.symm
    obtain ⟨s, hs⟩ := parameter_dvd_of_value_zero r hr
    rw [he, hs, map_mul]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [firstCoordinate])))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ⟨rfl⟩
    · exact (mem_maximal_iff _).mpr value_firstCoordinate
    · exact (mem_maximal_iff _).mpr value_secondCoordinate

end
end Ueda.Extension.AnalyticPlaneGerm
