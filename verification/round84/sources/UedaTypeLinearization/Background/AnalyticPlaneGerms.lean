module
public import UedaTypeLinearization.Background.CoefficientResultantGerms
public import UedaTypeLinearization.Background.WeierstrassNoetherianCriterion

/-! Actual analytic function germs on C² and the coefficient-polynomial map.
No formal power series or unproved ring equivalence is substituted. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false

def analyticPlaneSubring : Subring (Germ (𝓝 (0 : ℂ × ℂ)) ℂ) where
  carrier := {u | ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = u}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro a ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

abbrev AnalyticPlaneGerm := ↥analyticPlaneSubring
namespace AnalyticPlaneGerm

def ofFun (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : AnalyticPlaneGerm :=
  ⟨f, f, hf, rfl⟩

def representative (a : AnalyticPlaneGerm) : ℂ × ℂ → ℂ := Classical.choose a.property
theorem representative_analytic (a : AnalyticPlaneGerm) : AnalyticAt ℂ a.representative 0 :=
  (Classical.choose_spec a.property).1
theorem representative_germ (a : AnalyticPlaneGerm) :
    (a.representative : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = a.val := (Classical.choose_spec a.property).2

def value : AnalyticPlaneGerm →+* ℂ := Germ.valueRingHom.comp analyticPlaneSubring.subtype

theorem isUnit_of_value_ne_zero (a : AnalyticPlaneGerm) (ha : value a ≠ 0) : IsUnit a := by
  have hv : a.representative 0 ≠ 0 := by
    have he : value a = a.representative 0 := congrArg Germ.value a.representative_germ.symm
    rwa [he] at ha
  let b := ofFun (fun z => (a.representative z)⁻¹) (a.representative_analytic.inv hv)
  refine isUnit_iff_exists_inv.mpr ⟨b, ?_⟩
  apply Subtype.ext
  change a.val * ((fun z => (a.representative z)⁻¹) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = 1
  rw [← a.representative_germ]
  apply Germ.coe_eq.mpr
  filter_upwards [a.representative_analytic.continuousAt.eventually_ne hv] with z hz
  exact mul_inv_cancel₀ hz

def polynomial : AnalyticCoefficientGerm[X] →+* AnalyticPlaneGerm where
  toFun p := ⟨AnalyticCoefficientGerm.planePolynomial p,
    AnalyticCoefficientGerm.planePolynomial_representative p⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' p q := Subtype.ext (map_add _ p q)
  map_mul' p q := Subtype.ext (map_mul _ p q)

theorem linear_tendsto_zero (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) :
    Tendsto L (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ × ℂ)) := by
  have h : ContinuousAt L (0 : ℂ × ℂ) := L.continuous.continuousAt
  simpa only [ContinuousAt, map_zero] using h

def pullLinear (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) : AnalyticPlaneGerm →+* AnalyticPlaneGerm where
  toFun a := ⟨a.val.compTendsto L (linear_tendsto_zero L), by
    obtain ⟨f, hf, he⟩ := a.property
    refine ⟨f ∘ L, hf.comp_of_eq (L.analyticAt 0) (map_zero L), ?_⟩
    rw [← he]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val + b.val).compTendsto L (linear_tendsto_zero L) =
      a.val.compTendsto L (linear_tendsto_zero L) + b.val.compTendsto L (linear_tendsto_zero L)
    rw [← he, ← hge]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val * b.val).compTendsto L (linear_tendsto_zero L) =
      a.val.compTendsto L (linear_tendsto_zero L) * b.val.compTendsto L (linear_tendsto_zero L)
    rw [← he, ← hge]
    rfl

theorem pullLinear_symm_apply (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (a : AnalyticPlaneGerm) :
    pullLinear L.symm (pullLinear L a) = a := by
  apply Subtype.ext
  obtain ⟨f, hf, he⟩ := a.property
  change (a.val.compTendsto L (linear_tendsto_zero L)).compTendsto L.symm
    (linear_tendsto_zero L.symm) = a.val
  rw [← he]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp)

end AnalyticPlaneGerm
end
end Ueda.Extension
