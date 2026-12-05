module

public import UedaTypeLinearization.CoverConstruction.SurfaceSectionTransport
public import UedaTypeLinearization.LocalExtension.TransverseLocalInverse
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Actual norm-one projection extension on a regular product chart

Round13: new and not compiled. A product chart is geometric input. The
holomorphic retraction and the continuous linear extension are CONSTRUCTED,
not fields postulating their existence. A constructor from the already
proved local transverse inverse is provided in the plane. Images of smaller
closed product boxes are compact, and the equation is the actual second
coordinate of the same chart. No new background assumption is introduced.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension
noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]

/-- An actual product coordinate neighborhood. The holomorphic data are
required only on the displayed box and its inverse image, not outside the
chart's meaningful domain. The zero section is the prescribed set C. -/
structure RegularProductChart (C : Set X) where
  chart : OpenPartialHomeomorph X (ℂ × ℂ)
  baseCenter : ℂ
  baseRadius : ℝ
  fiberRadius : ℝ
  base_pos : 0 < baseRadius
  fiber_pos : 0 < fiberRadius
  product_target : ball baseCenter baseRadius ×ˢ ball (0 : ℂ) fiberRadius ⊆ chart.target
  forward_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart
    (chart.source ∩ chart ⁻¹' (ball baseCenter baseRadius ×ˢ ball (0 : ℂ) fiberRadius))
  inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart.symm
    (ball baseCenter baseRadius ×ˢ ball (0 : ℂ) fiberRadius)
  zero_iff : ∀ x ∈ chart.source ∩ chart ⁻¹'
      (ball baseCenter baseRadius ×ˢ ball (0 : ℂ) fiberRadius),
    (chart x).2 = 0 ↔ x ∈ C

namespace RegularProductChart
variable {C : Set X}

def box (P : RegularProductChart C) : Set (ℂ × ℂ) :=
  ball P.baseCenter P.baseRadius ×ˢ ball (0 : ℂ) P.fiberRadius

def domain (P : RegularProductChart C) : Set X := P.chart.source ∩ P.chart ⁻¹' P.box

def center (P : RegularProductChart C) : Set X := C ∩ P.domain

def normalCoordinate (P : RegularProductChart C) (x : X) : ℂ := (P.chart x).2

def zeroSection (P : RegularProductChart C) (z : ℂ) : X := P.chart.symm (z, 0)

def projection (P : RegularProductChart C) (x : X) : X :=
  P.chart.symm ((P.chart x).1, 0)

theorem domain_open (P : RegularProductChart C) : IsOpen P.domain :=
  P.chart.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)

theorem inverse_mem_domain (P : RegularProductChart C) {z : ℂ × ℂ} (hz : z ∈ P.box) :
    P.chart.symm z ∈ P.domain := by
  refine ⟨P.chart.map_target (P.product_target hz), ?_⟩
  change P.chart (P.chart.symm z) ∈ P.box
  rwa [P.chart.right_inv (P.product_target hz)]

theorem domain_eq_image (P : RegularProductChart C) :
    P.domain = P.chart.symm '' P.box := by
  exact (P.chart.symm_image_eq_source_inter_preimage P.product_target).symm

theorem zeroSection_mem_center (P : RegularProductChart C)
    {z : ℂ} (hz : z ∈ ball P.baseCenter P.baseRadius) : P.zeroSection z ∈ P.center := by
  have hb : (z, (0 : ℂ)) ∈ P.box := ⟨hz, mem_ball_self P.fiber_pos⟩
  have hd := P.inverse_mem_domain hb
  refine ⟨(P.zero_iff _ hd).mp ?_, hd⟩
  change (P.chart (P.chart.symm (z, 0))).2 = 0
  rw [P.chart.right_inv (P.product_target hb)]

theorem chart_zeroSection (P : RegularProductChart C)
    {z : ℂ} (hz : z ∈ ball P.baseCenter P.baseRadius) :
    P.chart (P.zeroSection z) = (z, 0) :=
  P.chart.right_inv (P.product_target ⟨hz, mem_ball_self P.fiber_pos⟩)

theorem center_eq_image (P : RegularProductChart C) :
    P.center = P.zeroSection '' ball P.baseCenter P.baseRadius := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨(P.chart x).1, hx.2.2.1, ?_⟩
    have hz := (P.zero_iff x hx.2).mpr hx.1
    have hpair : ((P.chart x).1, (0 : ℂ)) = P.chart x := Prod.ext rfl hz.symm
    change P.chart.symm ((P.chart x).1, 0) = x
    rw [hpair, P.chart.left_inv hx.2.1]
  · rintro x ⟨z, hz, rfl⟩
    exact P.zeroSection_mem_center hz

theorem projection_mem_center (P : RegularProductChart C) {x : X} (hx : x ∈ P.domain) :
    P.projection x ∈ P.center := P.zeroSection_mem_center hx.2.1

theorem projection_fixes_center (P : RegularProductChart C) :
    EqOn P.projection id P.center := by
  intro x hx
  have hz := (P.zero_iff x hx.2).mpr hx.1
  have hp : ((P.chart x).1, (0 : ℂ)) = P.chart x := Prod.ext rfl hz.symm
  change P.chart.symm ((P.chart x).1, 0) = x
  rw [hp, P.chart.left_inv hx.2.1]

/-- Projection is holomorphic on the SAME actual extension domain. -/
theorem projection_holomorphic (P : RegularProductChart C) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ P.projection P.domain := by
  have hlin : ContDiff ℂ ∞ (fun z : ℂ × ℂ => (z.1, (0 : ℂ))) :=
    contDiff_fst.prodMk contDiff_const
  have hzero : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun z : ℂ × ℂ => (z.1, (0 : ℂ))) (univ : Set (ℂ × ℂ)) :=
    hlin.contDiffOn.contMDiffOn
  have hcomp := hzero.comp P.forward_holomorphic (fun _ _ => mem_univ _)
  exact P.inverse_holomorphic.comp hcomp
    (fun x hx => ⟨hx.2.1, mem_ball_self P.fiber_pos⟩)

/-- Directly supplies the inherited Condition-II interface. -/
def retraction (P : RegularProductChart C) :
    Ueda.HolomorphicRetraction 𝓘(ℂ, ℂ × ℂ) P.center P.domain where
  ambient_open := P.domain_open
  center_subset := inter_subset_right
  toFun := P.projection
  mapsTo_center := fun _ hx => P.projection_mem_center hx
  fixes_center := P.projection_fixes_center
  holomorphic := P.projection_holomorphic

/-- The extension is literally composition with the zero-section projection. -/
def extension (P : RegularProductChart C) :
    ↥(surfaceBoundedHolomorphicSections P.center) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections P.domain) :=
  surfaceSectionsPullback P.projection P.domain P.domain_open P.projection_holomorphic
    P.domain P.center Subset.rfl (fun _ hx => P.projection_mem_center hx)

@[simp] theorem extension_apply (P : RegularProductChart C)
    (f : ↥(surfaceBoundedHolomorphicSections P.center)) (x : ↥P.domain) :
    (P.extension f).val x = f.val ⟨P.projection x.val, P.projection_mem_center x.property⟩ := rfl

theorem norm_extension_le_one (P : RegularProductChart C) : ‖P.extension‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [extension, one_mul] using norm_surfaceSectionsPullback_apply_le P.projection
    P.domain P.domain_open P.projection_holomorphic P.domain P.center Subset.rfl
    (fun _ hx => P.projection_mem_center hx) f

theorem extension_restricts (P : RegularProductChart C)
    (f : ↥(surfaceBoundedHolomorphicSections P.center)) (x : ↥P.center) :
    (P.extension f).val ⟨x.val, x.property.2⟩ = f.val x := by
  rw [extension_apply]
  exact congrArg f.val (Subtype.ext (P.projection_fixes_center x.property))

/-- Constant along actual fibers, not merely bounded on each fiber. -/
theorem extension_constant_on_fibers (P : RegularProductChart C)
    (f : ↥(surfaceBoundedHolomorphicSections P.center)) (x y : ↥P.domain)
    (hxy : (P.chart x.val).1 = (P.chart y.val).1) :
    (P.extension f).val x = (P.extension f).val y := by
  rw [extension_apply, extension_apply]
  apply congrArg f.val
  apply Subtype.ext
  change P.chart.symm ((P.chart x.val).1, 0) = P.chart.symm ((P.chart y.val).1, 0)
  rw [hxy]

/-- The scalar interface on the same center/domain, with bound one. -/
def scalarExtension (P : RegularProductChart C) :
    Ueda.ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ) P.center P.domain 1 where
  ambient_open := P.domain_open
  center_subset := inter_subset_right
  factor_nonneg := zero_le_one
  extend := by
    intro a ha M hM hbound
    refine ⟨a ∘ P.projection, P.retraction.pullback_locally_holomorphic a ha, ?_, ?_⟩
    · intro x hx
      change a (P.projection x) = a x
      rw [P.projection_fixes_center hx, id_def]
    · intro x hx
      simpa only [Function.comp_apply, one_mul] using hbound _ (P.projection_mem_center hx)

/-- Shrink a product chart WITHOUT changing its map, inverse, or equation. -/
def shrink (P : RegularProductChart C) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w) (hrP : r ≤ P.baseRadius) (hwP : w ≤ P.fiberRadius) :
    RegularProductChart C where
  chart := P.chart
  baseCenter := P.baseCenter
  baseRadius := r
  fiberRadius := w
  base_pos := hr
  fiber_pos := hw
  product_target := fun _ hz => P.product_target
    ⟨ball_subset_ball hrP hz.1, ball_subset_ball hwP hz.2⟩
  forward_holomorphic := P.forward_holomorphic.mono
    (fun _ hx => ⟨hx.1, ball_subset_ball hrP hx.2.1, ball_subset_ball hwP hx.2.2⟩)
  inverse_holomorphic := P.inverse_holomorphic.mono
    (fun _ hz => ⟨ball_subset_ball hrP hz.1, ball_subset_ball hwP hz.2⟩)
  zero_iff := fun x hx => P.zero_iff x
    ⟨hx.1, ball_subset_ball hrP hx.2.1, ball_subset_ball hwP hx.2.2⟩

theorem shrink_domain_subset (P : RegularProductChart C) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w) (hrP : r ≤ P.baseRadius) (hwP : w ≤ P.fiberRadius) :
    (P.shrink r w hr hw hrP hwP).domain ⊆ P.domain := by
  intro x hx
  exact ⟨hx.1, ball_subset_ball hrP hx.2.1, ball_subset_ball hwP hx.2.2⟩

/-- The center does not depend on the positive transverse width. -/
theorem shrink_center_eq (P : RegularProductChart C) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w) (hrP : r ≤ P.baseRadius) (hwP : w ≤ P.fiberRadius) :
    (P.shrink r w hr hw hrP hwP).center = P.zeroSection '' ball P.baseCenter r := by
  exact (P.shrink r w hr hw hrP hwP).center_eq_image

/-- Compact closure follows from a STRICT outer margin in both variables. -/
theorem shrink_domain_closure_compact [T2Space X] (P : RegularProductChart C) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w) (hrP : r < P.baseRadius) (hwP : w < P.fiberRadius) :
    IsCompact (closure (P.shrink r w hr hw hrP.le hwP.le).domain) ∧
      closure (P.shrink r w hr hw hrP.le hwP.le).domain ⊆ P.domain := by
  let K := closedBall P.baseCenter r ×ˢ closedBall (0 : ℂ) w
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKP : K ⊆ P.box := fun z hz =>
    ⟨closedBall_subset_ball hrP hz.1, closedBall_subset_ball hwP hz.2⟩
  have hi : IsCompact (P.chart.symm '' K) :=
    hK.image_of_continuousOn (P.inverse_holomorphic.continuousOn.mono hKP)
  have hsub : (P.shrink r w hr hw hrP.le hwP.le).domain ⊆ P.chart.symm '' K := by
    rw [(P.shrink r w hr hw hrP.le hwP.le).domain_eq_image]
    exact image_mono (fun z hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩)
  have hcl := closure_minimal hsub hi.isClosed
  refine ⟨hi.of_isClosed_subset isClosed_closure hcl, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hcl hx
  exact P.inverse_mem_domain (hKP hz)

theorem continuousAt_inverse_zero (P : RegularProductChart C) {z : ℂ}
    (hz : z ∈ ball P.baseCenter P.baseRadius) :
    ContinuousAt P.chart.symm (z, 0) :=
  P.inverse_holomorphic.continuousOn.continuousAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz, mem_ball_self P.fiber_pos⟩)

end RegularProductChart

/-- The proven inverse theorem supplies product chart data in the plane.
This constructor retains the original defining function, rather than replacing
its normal coordinate by a Weierstrass polynomial. -/
def regularProductChartOfInverseBranch {s : ℂ × ℂ → ℂ} {V C : Set (ℂ × ℂ)}
    {p : ℂ × ℂ} (B : TransverseInverseBranch s V p)
    (hs : AnalyticOnNhd ℂ s V) (hzero : ∀ x ∈ V, s x = 0 ↔ x ∈ C) :
    RegularProductChart C where
  chart := B.chart
  baseCenter := p.1
  baseRadius := B.horizontalRadius
  fiberRadius := B.transverseRadius
  base_pos := B.horizontal_pos
  fiber_pos := B.transverse_pos
  product_target := B.product_target
  forward_holomorphic := by
    have h : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
        (fun z : ℂ × ℂ => (z.1, s z)) B.source :=
      (B.analyticOnNhd_forward hs).contDiffOn_of_completeSpace.contMDiffOn
    change ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ B.chart B.source
    rw [B.chart_eq]
    simpa only [TransverseInverseBranch.source, TransverseInverseBranch.targetBox,
      B.chart_eq] using h
  inverse_holomorphic := B.inverse_analytic.contDiffOn_of_completeSpace.contMDiffOn
  zero_iff := by
    intro x hx
    have he : (B.chart x).2 = s x := by rw [B.chart_eq]
    rw [he]
    exact hzero x (B.source_subset hx)

theorem regularProductChartOfInverseBranch_equation
    {s : ℂ × ℂ → ℂ} {V C : Set (ℂ × ℂ)} {p : ℂ × ℂ}
    (B : TransverseInverseBranch s V p) (hs : AnalyticOnNhd ℂ s V)
    (hzero : ∀ x ∈ V, s x = 0 ↔ x ∈ C) (x : ℂ × ℂ) :
    (regularProductChartOfInverseBranch B hs hzero).normalCoordinate x = s x := by
  change (B.chart x).2 = s x
  rw [B.chart_eq]

end
end Ueda.Extension
