module

public import UedaTypeLinearization.LocalExtension.ResultantTransversality
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Actual analytic inverse branches for (x,y) -> (x,s(x,y))

Round10: UNCOMPILED new scripts. This uses mathlib's inverse theorem, not a
new background input. A branch is an OUTPUT carrying an actual open partial
homeomorphism and its analytic inverse on a product. Its inverse image lies
inside the original prescribed open set; the first coordinate is unchanged.

The use of ContDiff order omega below is important: it supplies analyticity
of the inverse. No inference from arbitrary real C-infinity to analyticity is
made. No single inverse branch over the entire annular region is asserted.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology ContDiff

namespace Ueda.Extension

noncomputable section

/-- Coordinates of an actual complex linear functional on C^2. -/
theorem complex_pair_linear_expansion (L : (ℂ × ℂ) →L[ℂ] ℂ) (z : ℂ × ℂ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hz : z = z.1 • ((1 : ℂ), (0 : ℂ)) + z.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  calc
    L z = L (z.1 • ((1 : ℂ), (0 : ℂ)) + z.2 • ((0 : ℂ), (1 : ℂ))) := congrArg L hz
    _ = z.1 * L (1, 0) + z.2 * L (0, 1) := by simp only [map_add, map_smul, smul_eq_mul]

/-- The triangular derivative (v1,L(v)) is explicitly invertible when its
vertical coefficient is nonzero. Invertibility is derived, not a hypothesis
on an otherwise unidentified Jacobian. -/
def transverseDerivativeEquiv (L : (ℂ × ℂ) →L[ℂ] ℂ) (hL : L (0, 1) ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun z := (z.1, L z)
  invFun z := (z.1, (z.2 - z.1 * L (1, 0)) / L (0, 1))
  map_add' z w := by ext <;> simp
  map_smul' a z := by ext <;> simp
  left_inv z := by
    apply Prod.ext
    · rfl
    · change (L z - z.1 * L (1, 0)) / L (0, 1) = z.2
      rw [complex_pair_linear_expansion L z]
      field_simp [hL]
      <;> ring
  right_inv z := by
    apply Prod.ext
    · rfl
    · change L (z.1, (z.2 - z.1 * L (1, 0)) / L (0, 1)) = z.2
      rw [complex_pair_linear_expansion]
      dsimp only
      field_simp [hL]
      <;> ring
  continuous_toFun := continuous_fst.prodMk L.continuous
  continuous_invFun := by fun_prop

/-- The vertical derivative of s is the (0,1) entry of its Frechet derivative. -/
theorem vertical_deriv_eq_fderiv (s : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hs : DifferentiableAt ℂ s p) :
    deriv (fun t => s (p.1, t)) p.2 = (fderiv ℂ s p) (0, 1) := by
  have h : HasFDerivAt (fun t : ℂ => s (p.1, t))
      ((fderiv ℂ s p).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) p.2 :=
    hs.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using h.hasDerivAt.deriv

/-- Actual local inverse output. The source chart may be larger, but its
inverse on the displayed target product always lands in the prescribed V.
The definition does not provide a constructor from arbitrary geometry. -/
structure TransverseInverseBranch (s : ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ))
    (p : ℂ × ℂ) where
  horizontalRadius : ℝ
  transverseRadius : ℝ
  horizontal_pos : 0 < horizontalRadius
  transverse_pos : 0 < transverseRadius
  chart : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  chart_eq : (chart : (ℂ × ℂ) → (ℂ × ℂ)) = fun z => (z.1, s z)
  center_source : p ∈ chart.source
  center_zero : s p = 0
  product_target : ball p.1 horizontalRadius ×ˢ ball (0 : ℂ) transverseRadius ⊆ chart.target
  inverse_analytic : AnalyticOnNhd ℂ chart.symm
    (ball p.1 horizontalRadius ×ˢ ball (0 : ℂ) transverseRadius)
  inverse_range : MapsTo chart.symm
    (ball p.1 horizontalRadius ×ˢ ball (0 : ℂ) transverseRadius) V

namespace TransverseInverseBranch

variable {s : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} {p : ℂ × ℂ}

def targetBox (B : TransverseInverseBranch s V p) : Set (ℂ × ℂ) :=
  ball p.1 B.horizontalRadius ×ˢ ball (0 : ℂ) B.transverseRadius

def source (B : TransverseInverseBranch s V p) : Set (ℂ × ℂ) :=
  B.chart.source ∩ B.chart ⁻¹' B.targetBox

def Y (B : TransverseInverseBranch s V p) (z : ℂ × ℂ) : ℂ := (B.chart.symm z).2

theorem isOpen_source (B : TransverseInverseBranch s V p) : IsOpen B.source :=
  B.chart.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)

theorem center_mem_source (B : TransverseInverseBranch s V p) : p ∈ B.source := by
  refine ⟨B.center_source, ?_⟩
  change B.chart p ∈ B.targetBox
  rw [B.chart_eq]
  exact ⟨mem_ball_self B.horizontal_pos, by simpa only [B.center_zero] using
    (mem_ball_self B.transverse_pos : (0 : ℂ) ∈ ball 0 B.transverseRadius)⟩

theorem source_subset (B : TransverseInverseBranch s V p) : B.source ⊆ V := by
  intro z hz
  have h := B.inverse_range hz.2
  rwa [B.chart.left_inv hz.1] at h

/-- Analyticity of the forward coordinate map on the actual restricted source. -/
theorem analyticOnNhd_forward (B : TransverseInverseBranch s V p)
    (hs : AnalyticOnNhd ℂ s V) :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ => (z.1, s z)) B.source :=
  analyticOnNhd_fst.prod (hs.mono B.source_subset)

/-- The inverse maps the entire target product into the actual restricted source. -/
theorem inverse_mem_source (B : TransverseInverseBranch s V p)
    {z : ℂ × ℂ} (hz : z ∈ B.targetBox) : B.chart.symm z ∈ B.source := by
  refine ⟨B.chart.symm.mapsTo (B.product_target hz), ?_⟩
  change B.chart (B.chart.symm z) ∈ B.targetBox
  rwa [B.chart.right_inv (B.product_target hz)]

/-- The displayed forward map and inverse are a bijection between the open
source and product, not merely a one-sided graph parameterization. -/
theorem image_source (B : TransverseInverseBranch s V p) :
    B.chart '' B.source = B.targetBox := by
  apply Set.Subset.antisymm
  · rintro z ⟨q, hq, rfl⟩
    exact hq.2
  · intro z hz
    exact ⟨B.chart.symm z, B.inverse_mem_source hz,
      B.chart.right_inv (B.product_target hz)⟩

theorem inverse_first_coordinate (B : TransverseInverseBranch s V p)
    {z : ℂ × ℂ} (hz : z ∈ B.targetBox) : (B.chart.symm z).1 = z.1 := by
  have h := B.chart.right_inv (B.product_target hz)
  rw [B.chart_eq] at h
  change ((B.chart.symm z).1, s (B.chart.symm z)) = z at h
  have hfst := congrArg (fun q : ℂ × ℂ => q.1) h
  exact hfst

theorem inverse_equation (B : TransverseInverseBranch s V p)
    {z : ℂ × ℂ} (hz : z ∈ B.targetBox) : s (z.1, B.Y z) = z.2 := by
  have h := B.chart.right_inv (B.product_target hz)
  rw [B.chart_eq] at h
  have hsnd := congrArg Prod.snd h
  change s (B.chart.symm z) = z.2 at hsnd
  have hpoint : B.chart.symm z = (z.1, B.Y z) := by
    apply Prod.ext
    · exact B.inverse_first_coordinate hz
    · rfl
  rwa [hpoint] at hsnd

theorem analyticOnNhd_Y (B : TransverseInverseBranch s V p) :
    AnalyticOnNhd ℂ B.Y B.targetBox := by
  intro z hz
  exact analyticAt_snd.comp (B.inverse_analytic z hz)

theorem center_Y (B : TransverseInverseBranch s V p) : B.Y (p.1, 0) = p.2 := by
  have h := B.chart.left_inv B.center_source
  rw [B.chart_eq] at h
  change B.chart.symm (p.1, s p) = p at h
  rw [B.center_zero] at h
  have hsnd := congrArg (fun q : ℂ × ℂ => q.2) h
  exact hsnd

theorem graph_mem_original_domain (B : TransverseInverseBranch s V p)
    {z : ℂ × ℂ} (hz : z ∈ B.targetBox) : (z.1, B.Y z) ∈ V := by
  have h := B.inverse_range hz
  have hpoint : B.chart.symm z = (z.1, B.Y z) := by
    apply Prod.ext
    · exact B.inverse_first_coordinate hz
    · rfl
  rwa [hpoint] at h

/-- Recenter an existing inverse branch at any zero in its source and reduce
its transverse width. The chart and inverse function do not change. -/
theorem exists_recenter_with_width (B : TransverseInverseBranch s V p)
    (q : ℂ × ℂ) (hq : q ∈ B.source) (hsq : s q = 0)
    (η : ℝ) (hη : 0 < η) (hηB : η ≤ B.transverseRadius) :
    ∃ C : TransverseInverseBranch s V q, C.transverseRadius = η := by
  have hbase : q.1 ∈ ball p.1 B.horizontalRadius := by
    have hqbox := hq.2
    change B.chart q ∈ B.targetBox at hqbox
    rw [B.chart_eq] at hqbox
    exact hqbox.1
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hbase)
  have hsub : ball q.1 r ×ˢ ball (0 : ℂ) η ⊆ B.targetBox := by
    intro z hz
    exact ⟨hrsub hz.1, ball_subset_ball hηB hz.2⟩
  refine ⟨{
    horizontalRadius := r
    transverseRadius := η
    horizontal_pos := hr
    transverse_pos := hη
    chart := B.chart
    chart_eq := B.chart_eq
    center_source := hq.1
    center_zero := hsq
    product_target := hsub.trans B.product_target
    inverse_analytic := B.inverse_analytic.mono hsub
    inverse_range := fun z hz => B.inverse_range (hsub hz)
  }, rfl⟩

end TransverseInverseBranch

/-- An actual local holomorphic inverse branch with image in the SAME
prescribed open domain. Uses the proved inverse theorem at analytic order
omega. The derivative's invertible triangular form is constructed explicitly. -/
theorem exists_transverseInverseBranch
    (s : ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ)) (hV : IsOpen V)
    (p : ℂ × ℂ) (hp : p ∈ V) (hs : AnalyticAt ℂ s p)
    (hs0 : s p = 0) (hvertical : deriv (fun t => s (p.1, t)) p.2 ≠ 0) :
    Nonempty (TransverseInverseBranch s V p) := by
  let L := fderiv ℂ s p
  have hL : L (0, 1) ≠ 0 := by
    simpa only [vertical_deriv_eq_fderiv s p hs.differentiableAt] using hvertical
  let eL := transverseDerivativeEquiv L hL
  let f : (ℂ × ℂ) → (ℂ × ℂ) := fun z => (z.1, s z)
  have hdf : HasFDerivAt f (eL : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
    have h := (hasFDerivAt_fst (p := p) (𝕜 := ℂ)).prodMk hs.differentiableAt.hasFDerivAt
    convert h using 1 <;> ext z <;> rfl
  have hfA : AnalyticAt ℂ f p := analyticAt_fst.prod hs
  have hf : ContDiffAt ℂ ω f p := hfA.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let H := hf.toOpenPartialHomeomorph f hdf hω
  have hsource : p ∈ H.source := hf.mem_toOpenPartialHomeomorph_source hdf hω
  have htarget : f p ∈ H.target := hf.image_mem_toOpenPartialHomeomorph_target hdf hω
  have hInv : ContDiffAt ℂ ω H.symm (f p) := hf.to_localInverse hdf hω
  have hvalue : H.symm (f p) = p := H.left_inv hsource
  have hdomain : H.symm ⁻¹' V ∈ 𝓝 (f p) := by
    apply hInv.continuousAt.preimage_mem_nhds
    rw [hvalue]
    exact hV.mem_nhds hp
  have hAnalytic : ∀ᶠ z in 𝓝 (f p), AnalyticAt ℂ H.symm z :=
    (hInv.eventually (by simp)).mono (fun _ hz => hz.analyticAt)
  have hW : (H.target ∩ H.symm ⁻¹' V ∩ {z | AnalyticAt ℂ H.symm z}) ∈ 𝓝 (p.1, 0) := by
    have h := inter_mem (inter_mem (H.open_target.mem_nhds htarget) hdomain) hAnalytic
    simpa only [f, hs0] using h
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  have hbox : ball p.1 r ×ˢ ball (0 : ℂ) ε ⊆
      H.target ∩ H.symm ⁻¹' V ∩ {z | AnalyticAt ℂ H.symm z} := by
    intro z hz
    exact hUW ⟨hrU hz.1, hεW hz.2⟩
  exact ⟨{
    horizontalRadius := r
    transverseRadius := ε
    horizontal_pos := hr
    transverse_pos := hε
    chart := H
    chart_eq := rfl
    center_source := hsource
    center_zero := hs0
    product_target := fun _ hz => (hbox hz).1.1
    inverse_analytic := fun _ hz => (hbox hz).2
    inverse_range := fun _ hz => (hbox hz).1.2
  }⟩

end
end Ueda.Extension
