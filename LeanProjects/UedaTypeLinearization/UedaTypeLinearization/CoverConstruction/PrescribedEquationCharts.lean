module

public import UedaTypeLinearization.CoverConstruction.AdaptedRegularSelection

/-!
# Regular product coordinates for a prescribed auxiliary equation

Round16: NEW, UNVERIFIED. The inverse-function theorem is reused from
TransverseLocalInverse. Neither a new inverse theorem nor existence of a
framed product chart is an external background assumption.

The remaining LOCAL input is an ordinary holomorphic coordinate chart in
which the prescribed equation is analytic and its vertical derivative is
nonzero. Deriving this input from the geometric regular-locus hypotheses
and actual conormal generators remains a separate obligation.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff Manifold
namespace Ueda.Extension
noncomputable section
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

/-- Lift an existing inverse branch, with exactly its original product target. -/
def liftPrescribedBranch (e : OpenPartialHomeomorph X (ℂ × ℂ))
    (s : X → ℂ) (V : Set (ℂ × ℂ)) (hVe : V ⊆ e.target) {q : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (e.symm z)) V q) :
    OpenPartialHomeomorph X (ℂ × ℂ) where
  toFun x := B.chart (e x)
  invFun z := e.symm (B.chart.symm z)
  source := e.source ∩ e ⁻¹' B.source
  target := B.targetBox
  map_source' := fun _ hx => hx.2.2
  map_target' := by
    intro z hz
    refine ⟨e.map_target (hVe (B.inverse_range hz)), ?_⟩
    change e (e.symm (B.chart.symm z)) ∈ B.source
    rw [e.right_inv (hVe (B.inverse_range hz))]
    exact B.inverse_mem_source hz
  left_inv' := by
    intro x hx
    change e.symm (B.chart.symm (B.chart (e x))) = x
    rw [B.chart.left_inv hx.2.1, e.left_inv hx.1]
  right_inv' := by
    intro z hz
    change B.chart (e (e.symm (B.chart.symm z))) = z
    rw [e.right_inv (hVe (B.inverse_range hz)), B.chart.right_inv (B.product_target hz)]
  open_source := e.isOpen_inter_preimage B.isOpen_source
  open_target := isOpen_ball.prod isOpen_ball
  continuousOn_toFun := B.chart.continuousOn.comp
    (e.continuousOn.mono inter_subset_left) (fun _ hx => hx.2.1)
  continuousOn_invFun := e.continuousOn_symm.comp B.inverse_analytic.continuousOn
    (fun _ hz => hVe (B.inverse_range hz))

theorem liftPrescribedBranch_forward_holomorphic
    (e : OpenPartialHomeomorph X (ℂ × ℂ))
    (he : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e e.source)
    (s : X → ℂ) (V : Set (ℂ × ℂ)) (hVe : V ⊆ e.target)
    (hs : AnalyticOnNhd ℂ (fun z => s (e.symm z)) V) {q : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (e.symm z)) V q) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (liftPrescribedBranch e s V hVe B) (liftPrescribedBranch e s V hVe B).source := by
  have hB : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ B.chart B.source := by
    rw [B.chart_eq]
    exact (B.analyticOnNhd_forward hs).contDiffOn_of_completeSpace.contMDiffOn
  exact hB.comp (he.mono inter_subset_left) (fun _ hx => hx.2)

theorem liftPrescribedBranch_inverse_holomorphic
    (e : OpenPartialHomeomorph X (ℂ × ℂ))
    (he : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target)
    (s : X → ℂ) (V : Set (ℂ × ℂ)) (hVe : V ⊆ e.target) {q : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (e.symm z)) V q) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (liftPrescribedBranch e s V hVe B).symm B.targetBox :=
  he.comp B.inverse_analytic.contDiffOn_of_completeSpace.contMDiffOn
    (fun _ hz => hVe (B.inverse_range hz))

theorem liftPrescribedBranch_normal
    (e : OpenPartialHomeomorph X (ℂ × ℂ))
    (s : X → ℂ) (V : Set (ℂ × ℂ)) (hVe : V ⊆ e.target) {q : ℂ × ℂ}
    (B : TransverseInverseBranch (fun z => s (e.symm z)) V q)
    {x : X} (hx : x ∈ (liftPrescribedBranch e s V hVe B).source) :
    (liftPrescribedBranch e s V hVe B x).2 = s x := by
  change (B.chart (e x)).2 = s x
  rw [B.chart_eq]
  change s (e.symm (e x)) = s x
  rw [e.left_inv hx.1]

/-- In the manuscript's regular model h(z)v, the vertical derivative is
exactly the prescribed base unit. This check needs no derivative of h. -/
theorem vertical_deriv_base_multiple (h : ℂ → ℂ) (q : ℂ × ℂ) :
    deriv (fun t : ℂ => h q.1 * t) q.2 = h q.1 := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id q.2).const_mul (h q.1)).deriv

/-- Ordinary local coordinate/derivative data, NOT a product-chart,
cover-existence, extension, estimate, or PreparedCover postulate. The
auxiliary label is retained instead of selecting an unrelated equation. -/
structure PrescribedRegularEquation (U : Λ → Set X) (σ : Λ → X → ℂ) (x : X) where
  index : Λ
  chart : OpenPartialHomeomorph X (ℂ × ℂ)
  coordinateDomain : Set (ℂ × ℂ)
  coordinate_open : IsOpen coordinateDomain
  coordinate_subset : coordinateDomain ⊆ chart.target
  point_source : x ∈ chart.source
  point_mem : chart x ∈ coordinateDomain
  forward_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart chart.source
  inverse_holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ chart.symm chart.target
  equation_analytic : AnalyticOnNhd ℂ (fun z => σ index (chart.symm z)) coordinateDomain
  maps_to_auxiliary : MapsTo chart.symm coordinateDomain (U index)
  vertical_nonzero : deriv (fun t => σ index (chart.symm ((chart x).1, t))) (chart x).2 ≠ 0

/-- The actual product chart and its equation identity are OUTPUTS. -/
theorem PrescribedRegularEquation.exists_productChart
    {U : Λ → Set X} {σ : Λ → X → ℂ} {x : X}
    (D : PrescribedRegularEquation U σ x) (C : Set X)
    (hzero : ∀ a, ∀ y ∈ U a, σ a y = 0 ↔ y ∈ C) (hx : x ∈ C) :
    ∃ P : RegularProductChart C, x ∈ P.center ∧ P.domain ⊆ U D.index ∧
      EqOn P.normalCoordinate (σ D.index) P.domain := by
  let e := D.chart
  let f : ℂ × ℂ → ℂ := fun z => σ D.index (e.symm z)
  have hxU : x ∈ U D.index := by
    have hh := D.maps_to_auxiliary D.point_mem
    rwa [e.left_inv D.point_source] at hh
  have hf0 : f (e x) = 0 := by
    change σ D.index (e.symm (e x)) = 0
    rw [e.left_inv D.point_source]
    exact (hzero D.index x hxU).mpr hx
  obtain ⟨B⟩ := exists_transverseInverseBranch f D.coordinateDomain D.coordinate_open
    (e x) D.point_mem (D.equation_analytic _ D.point_mem) hf0 D.vertical_nonzero
  let H := liftPrescribedBranch e (σ D.index) D.coordinateDomain D.coordinate_subset B
  have hHU : H.source ⊆ U D.index := by
    intro y hy
    have hh := D.maps_to_auxiliary (B.source_subset hy.2)
    rwa [e.left_inv hy.1] at hh
  have hnormal : ∀ y ∈ H.source, (H y).2 = σ D.index y :=
    fun _ hy => liftPrescribedBranch_normal e (σ D.index) D.coordinateDomain
      D.coordinate_subset B hy
  let P : RegularProductChart C := {
    chart := H
    baseCenter := (e x).1
    baseRadius := B.horizontalRadius
    fiberRadius := B.transverseRadius
    base_pos := B.horizontal_pos
    fiber_pos := B.transverse_pos
    product_target := Subset.rfl
    forward_holomorphic := (liftPrescribedBranch_forward_holomorphic e
      D.forward_holomorphic (σ D.index) D.coordinateDomain D.coordinate_subset
      D.equation_analytic B).mono inter_subset_left
    inverse_holomorphic := liftPrescribedBranch_inverse_holomorphic e
      D.inverse_holomorphic (σ D.index) D.coordinateDomain D.coordinate_subset B
    zero_iff := by
      intro y hy
      rw [hnormal y hy.1]
      exact hzero D.index y (hHU hy.1)
  }
  have hxH : x ∈ H.source := ⟨D.point_source, B.center_mem_source⟩
  refine ⟨P, ⟨hx, hxH, H.map_source hxH⟩,
    (fun _ hy => hHU hy.1), ?_⟩
  intro y hy
  exact hnormal y hy.1

end
end Ueda.Extension
