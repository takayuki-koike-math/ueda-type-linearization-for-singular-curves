module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Complex parameter regularity of a fixed circle integral

Round7 / UNCOMPILED at first delivery.

The input is joint C^1 regularity of the integrand on U x circle, with U open.
The derivative of the integrand, its continuity, and the interval-integral
hypotheses are derived in the proof, not additional inputs. The real circle
parameter is used only for continuity; the parameter derivative is COMPLEX.
Mathlib's compact interval theorem derives its local domination internally.

This module does not assert Cauchy division or extension from a structure sheaf.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped Topology Interval ContDiff

namespace Ueda.Extension

noncomputable section

/-- A fixed-contour integral is complex differentiable in an open parameter
set if the integrand is jointly complex C^1 on the product with the circle.
The circle parametrization and its derivative are explicitly retained. -/
theorem differentiableOn_circleIntegral_of_joint_contDiffOn
    {U : Set ℂ} (hU : IsOpen U) (f : ℂ → ℂ → ℂ)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ContDiffOn ℂ 1 f.uncurry (U ×ˢ sphere z₀ ρ)) :
    DifferentiableOn ℂ (fun x => ∮ t in C(z₀, ρ), f x t) U := by
  let γ : ℝ → ℂ := circleMap z₀ ρ
  let w : ℝ → ℂ := deriv γ
  let G : ℂ → ℝ → ℂ := fun x θ => w θ • f x (γ θ)
  have hγ : Continuous γ := continuous_circleMap z₀ ρ
  have hγmem (θ : ℝ) : γ θ ∈ sphere z₀ ρ :=
    circleMap_mem_sphere z₀ hρ θ
  have hw : Continuous w := by
    change Continuous (fun θ : ℝ => deriv (circleMap z₀ ρ) θ)
    simp only [deriv_circleMap]
    fun_prop
  have hpath : Continuous (fun p : ℂ × ℝ => (p.1, γ p.2)) :=
    continuous_fst.prodMk (hγ.comp continuous_snd)
  have hmaps : MapsTo (fun p : ℂ × ℝ => (p.1, γ p.2))
      (U ×ˢ [[0, 2 * Real.pi]]) (U ×ˢ sphere z₀ ρ) := by
    intro p hp
    exact ⟨hp.1, hγmem p.2⟩
  have hslice (t : ℂ) (ht : t ∈ sphere z₀ ρ) :
      DifferentiableOn ℂ (fun x => f x t) U := by
    have hi : DifferentiableOn ℂ (fun x : ℂ => (x, t)) U := by fun_prop
    exact hf.differentiableOn_one.comp hi
      (fun x hx => (⟨hx, ht⟩ : (x, t) ∈ U ×ˢ sphere z₀ ρ))
  have hpartial : ContinuousOn
      (fun p : ℂ × ℂ => fderiv ℂ (fun x => f x p.2) p.1)
      (U ×ˢ sphere z₀ ρ) :=
    (hf.fderiv_left hU (n := 0)).continuousOn
  have hGcont : ContinuousOn G.uncurry (U ×ˢ [[0, 2 * Real.pi]]) := by
    exact (hw.comp continuous_snd).continuousOn.smul
      (hf.continuousOn.comp hpath.continuousOn hmaps)
  have hGdiff : ∀ θ ∈ [[0, 2 * Real.pi]],
      DifferentiableOn ℂ (fun x => G x θ) U := by
    intro θ _
    exact (hslice (γ θ) (hγmem θ)).const_smul (w θ)
  have hGpartial : ContinuousOn
      (fun p : ℂ × ℝ => fderiv ℂ (fun x => G x p.2) p.1)
      (U ×ˢ [[0, 2 * Real.pi]]) := by
    have hcont : ContinuousOn
        (fun p : ℂ × ℝ => w p.2 • fderiv ℂ (fun x => f x (γ p.2)) p.1)
        (U ×ˢ [[0, 2 * Real.pi]]) :=
      (hw.comp continuous_snd).continuousOn.smul
        (hpartial.comp hpath.continuousOn hmaps)
    apply hcont.congr
    intro p hp
    exact (((hslice (γ p.2) (hγmem p.2) p.1 hp.1).differentiableAt
      (hU.mem_nhds hp.1)).hasFDerivAt.const_smul (w p.2)).fderiv
  intro x hx
  have hder := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (f := G) (a := 0) (b := 2 * Real.pi) (hU.mem_nhds hx)
    hGcont hGdiff hGpartial
  change DifferentiableWithinAt ℂ (fun y => ∫ θ : ℝ in 0..2 * Real.pi, G y θ) U x
  exact hder.differentiableAt.differentiableWithinAt

/-- Joint analyticity before integration gives analyticity AFTER integration.
The last step uses the one-complex-variable Cauchy theorem, not an assumed
principle interchanging integration and analyticity. -/
theorem analyticOnNhd_circleIntegral_of_joint_analyticOnNhd
    {U : Set ℂ} (hU : IsOpen U) (f : ℂ → ℂ → ℂ)
    (z₀ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : AnalyticOnNhd ℂ f.uncurry (U ×ˢ sphere z₀ ρ)) :
    AnalyticOnNhd ℂ (fun x => ∮ t in C(z₀, ρ), f x t) U := by
  exact (differentiableOn_circleIntegral_of_joint_contDiffOn hU f z₀ ρ hρ
    hf.contDiffOn_of_completeSpace).analyticOnNhd hU

end
end Ueda.Extension
