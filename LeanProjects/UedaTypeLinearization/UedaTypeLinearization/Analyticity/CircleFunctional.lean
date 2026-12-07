module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Analytic.Constructions

/-! Cauchy integration as a continuous linear functional on actual continuous
functions on a circle. No analyticity or geometric background input is used. -/
@[expose] public section
noncomputable section
open Set Metric Complex
open scoped Topology
namespace Ueda.Analyticity
attribute [local instance] Classical.propDecidable

def circleExtend {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ)) (z : ℂ) : ℂ :=
  if h : z ∈ sphere c R then f ⟨z, h⟩ else 0

@[simp] theorem circleExtend_on {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ))
    (z : ℂ) (hz : z ∈ sphere c R) : circleExtend f z = f ⟨z, hz⟩ := by
  simp only [circleExtend, dif_pos hz]

theorem continuousOn_circleExtend {c : ℂ} {R : ℝ} (f : C(sphere c R, ℂ)) :
    ContinuousOn (circleExtend f) (sphere c R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : sphere c R => circleExtend f z)
  have he : (fun z : sphere c R => circleExtend f z) = f :=
    funext (fun z => circleExtend_on f z z.property)
  rw [he]
  exact f.continuous

def circleFunctional (c : ℂ) (R : ℝ) (hR : 0 ≤ R) : C(sphere c R, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∮ z in C(c, R), circleExtend f z
      map_add' := by
        intro f g
        have he : circleExtend (f + g) = circleExtend f + circleExtend g := by
          funext z
          by_cases hz : z ∈ sphere c R
          · simp only [circleExtend, dif_pos hz, Pi.add_apply, ContinuousMap.add_apply]
          · simp only [circleExtend, dif_neg hz, Pi.add_apply, add_zero]
        rw [he]
        exact circleIntegral.integral_add
          ((continuousOn_circleExtend f).circleIntegrable hR)
          ((continuousOn_circleExtend g).circleIntegrable hR)
      map_smul' := by
        intro a f
        have he : circleExtend (a • f) = a • circleExtend f := by
          funext z
          by_cases hz : z ∈ sphere c R
          · simp only [circleExtend, dif_pos hz, Pi.smul_apply, ContinuousMap.smul_apply]
          · simp only [circleExtend, dif_neg hz, Pi.smul_apply, smul_zero]
        rw [he]
        exact circleIntegral.integral_smul a _ c R }
    (2 * Real.pi * R) (fun f =>
      circleIntegral.norm_integral_le_of_norm_le_const hR (fun z hz => by
        rw [circleExtend_on f z hz]
        exact ContinuousMap.norm_coe_le_norm f ⟨z, hz⟩))

theorem circleFunctional_eq (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (f : C(sphere c R, ℂ)) (g : ℂ → ℂ)
    (he : ∀ z (hz : z ∈ sphere c R), f ⟨z, hz⟩ = g z) :
    circleFunctional c R hR f = ∮ z in C(c, R), g z := by
  apply circleIntegral.integral_congr hR
  intro z hz
  exact (circleExtend_on f z hz).trans (he z hz)

end Ueda.Analyticity
