module
public import UedaTypeLinearization.Analyticity.CircleFunctional
public import Mathlib.Topology.ContinuousMap.Units

/-! The two-variable Cauchy kernel is analytic as an element of a Banach
algebra of continuous functions. Its inverse is the genuine Banach-algebra
inverse, and the evaluation lemmas identify it with the usual scalar kernel. -/
@[expose] public section
noncomputable section
open Set Metric Complex
namespace Ueda.Analyticity
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]

def doubleKernel (a b g : C(T, ℂ)) (z : ℂ × ℂ) : C(T, ℂ) :=
  Ring.inverse (a - z.1 • 1) * Ring.inverse (b - z.2 • 1) * g

theorem kernelDenominator_isUnit (a : C(T, ℂ)) (w : ℂ)
    (ha : ∀ t, a t ≠ w) : IsUnit (a - w • 1) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro t
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one, sub_ne_zero] using ha t

theorem analyticAt_doubleKernel (a b g : C(T, ℂ)) (z : ℂ × ℂ)
    (ha : ∀ t, a t ≠ z.1) (hb : ∀ t, b t ≠ z.2) :
    AnalyticAt ℂ (doubleKernel a b g) z := by
  have h₁ : AnalyticAt ℂ (fun w : ℂ × ℂ => a - w.1 • (1 : C(T, ℂ))) z :=
    analyticAt_const.sub (analyticAt_fst.smul analyticAt_const)
  have h₂ : AnalyticAt ℂ (fun w : ℂ × ℂ => b - w.2 • (1 : C(T, ℂ))) z :=
    analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)
  have hi₁ : AnalyticAt ℂ Ring.inverse (a - z.1 • (1 : C(T, ℂ))) :=
    (kernelDenominator_isUnit a z.1 ha).unit_spec ▸
      analyticAt_inverse (𝕜 := ℂ) (kernelDenominator_isUnit a z.1 ha).unit
  have hi₂ : AnalyticAt ℂ Ring.inverse (b - z.2 • (1 : C(T, ℂ))) :=
    (kernelDenominator_isUnit b z.2 hb).unit_spec ▸
      analyticAt_inverse (𝕜 := ℂ) (kernelDenominator_isUnit b z.2 hb).unit
  exact ((hi₁.comp_of_eq h₁ rfl).mul (hi₂.comp_of_eq h₂ rfl)).mul analyticAt_const

theorem kernelInverse_apply (a : C(T, ℂ)) (w : ℂ)
    (ha : ∀ t, a t ≠ w) (t : T) :
    Ring.inverse (a - w • (1 : C(T, ℂ))) t = (a t - w)⁻¹ := by
  let e : C(T, ℂ) →* ℂ :=
    { toFun := fun f => f t, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he := (kernelDenominator_isUnit a w ha).map_ringInverse e
  change Ring.inverse (a - w • (1 : C(T, ℂ))) t =
    Ring.inverse ((a - w • (1 : C(T, ℂ))) t) at he
  simpa only [Ring.inverse_eq_inv, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] using he

theorem doubleKernel_apply (a b g : C(T, ℂ)) (z : ℂ × ℂ)
    (ha : ∀ t, a t ≠ z.1) (hb : ∀ t, b t ≠ z.2) (t : T) :
    doubleKernel a b g z t = (a t - z.1)⁻¹ * (b t - z.2)⁻¹ * g t := by
  simp only [doubleKernel, ContinuousMap.mul_apply, kernelInverse_apply a z.1 ha,
    kernelInverse_apply b z.2 hb]

def doubleCircleFunctional (c d : ℂ) (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    C(sphere c R × sphere d S, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => circleFunctional c R hR
        ⟨fun x => circleFunctional d S hS (f.curry x),
          (circleFunctional d S hS).continuous.comp f.curry.continuous⟩
      map_add' := by
        intro f g
        change circleFunctional c R hR _ = _
        rw [← map_add]
        congr 1
        ext x
        exact map_add (circleFunctional d S hS) (f.curry x) (g.curry x)
      map_smul' := by
        intro a f
        change circleFunctional c R hR _ = _
        rw [← map_smul]
        congr 1
        ext x
        exact map_smul (circleFunctional d S hS) a (f.curry x) }
    (‖circleFunctional c R hR‖ * ‖circleFunctional d S hS‖) (by
      intro f
      change ‖circleFunctional c R hR _‖ ≤ _
      rw [mul_assoc]
      apply (circleFunctional c R hR).le_opNorm_of_le
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      apply (circleFunctional d S hS).le_opNorm_of_le
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      exact f.norm_coe_le_norm (x, y))

end Ueda.Analyticity
