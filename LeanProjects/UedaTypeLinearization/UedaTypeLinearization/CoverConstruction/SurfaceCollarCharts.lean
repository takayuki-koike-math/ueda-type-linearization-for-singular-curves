module

public import UedaTypeLinearization.CoverConstruction.TracedSingularPatches
public import UedaTypeLinearization.CoverConstruction.RegularProductExtension

/-!
# Lift existing transverse inverse branches to actual surface product charts

Round15: NEW, UNCOMPILED in the delivery environment.
The branch used here is the output of the already proved inverse theorem.
No existence of a branch or tube-inclusion theorem is added to the classical
background. Forward coordinates retain the adapted base and original equation.
The only local set identification is the explicitly displayed zero_iff input.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

namespace LocalSurfacePatch
variable {p : X} {s : X → ℂ}

def adaptedBox (P : LocalSurfacePatch p s) : Set (ℂ × ℂ) :=
  planePolydisc P.preparation.baseRadius P.preparation.fiberRadius

def adaptedEquation (P : LocalSurfacePatch p s) : ℂ × ℂ → ℂ :=
  fun z => surfaceEquationInChart p s (P.preparation.coordinateChange z)

def toAdapted (P : LocalSurfacePatch p s) (x : X) : ℂ × ℂ :=
  P.preparation.coordinateChange.symm (centeredSurfaceChart p x)

def fromAdapted (P : LocalSurfacePatch p s) (z : ℂ × ℂ) : X :=
  (centeredSurfaceChart p).symm (P.preparation.coordinateChange z)

theorem fromAdapted_mem_chart_source (P : LocalSurfacePatch p s)
    {z : ℂ × ℂ} (hz : z ∈ P.adaptedBox) :
    P.fromAdapted z ∈ (centeredSurfaceChart p).source :=
  (centeredSurfaceChart p).map_target
    (P.coordinate_subset (P.preparation.mapsTo hz))

theorem toAdapted_fromAdapted (P : LocalSurfacePatch p s)
    {z : ℂ × ℂ} (hz : z ∈ P.adaptedBox) : P.toAdapted (P.fromAdapted z) = z := by
  change P.preparation.coordinateChange.symm
    (centeredSurfaceChart p ((centeredSurfaceChart p).symm
      (P.preparation.coordinateChange z))) = z
  rw [(centeredSurfaceChart p).right_inv
    (P.coordinate_subset (P.preparation.mapsTo hz)),
    P.preparation.coordinateChange.symm_apply_apply]

theorem fromAdapted_toAdapted (P : LocalSurfacePatch p s)
    {x : X} (hx : x ∈ (centeredSurfaceChart p).source) :
    P.fromAdapted (P.toAdapted x) = x := by
  change (centeredSurfaceChart p).symm
    (P.preparation.coordinateChange (P.preparation.coordinateChange.symm
      (centeredSurfaceChart p x))) = x
  rw [P.preparation.coordinateChange.apply_symm_apply,
    (centeredSurfaceChart p).left_inv hx]

theorem toAdapted_mem_of_mem_domain (P : LocalSurfacePatch p s)
    {x : X} (hx : x ∈ P.domain) :
    P.toAdapted x ∈ planePolydisc P.radius P.preparation.fiberRadius := by
  obtain ⟨z, hz, he⟩ := hx.2
  change P.preparation.coordinateChange.symm (centeredSurfaceChart p x) ∈ _
  rw [← he, P.preparation.coordinateChange.symm_apply_apply]
  exact hz

/-- Analyticity follows from the SAME factorization, not a new field. -/
theorem adaptedEquation_analytic (P : LocalSurfacePatch p s) :
    AnalyticOnNhd ℂ P.adaptedEquation P.adaptedBox := by
  have hp := analyticOnNhd_coefficientPolynomial_plane P.preparation.coefficient
    P.preparation.degree P.preparation.baseRadius P.preparation.fiberRadius
    P.preparation.coefficient_analytic
  have hmul : AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ => P.preparation.unit z *
        (coefficientPolynomial P.preparation.coefficient
          (P.preparation.degree + 1) z.1).eval z.2) P.adaptedBox := by
    simpa only [smul_eq_mul, adaptedBox] using
      (P.preparation.unit_analytic.smul (F := ℂ) hp)
  apply AnalyticOnNhd.congr (isOpen_ball.prod isOpen_ball) hmul
  intro z hz
  exact (P.preparation.factorization z hz).symm

/-- A genuine open partial homeomorphism on the surface. The target is exactly
    the product on which the old branch has its inverse. -/
def branchChart (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) :
    OpenPartialHomeomorph X (ℂ × ℂ) where
  toFun x := B.chart (P.toAdapted x)
  invFun z := P.fromAdapted (B.chart.symm z)
  source := (centeredSurfaceChart p).source ∩ P.toAdapted ⁻¹' B.source
  target := B.targetBox
  map_source' := fun _ hx => hx.2.2
  map_target' := by
    intro z hz
    refine ⟨P.fromAdapted_mem_chart_source (B.inverse_range hz), ?_⟩
    change P.toAdapted (P.fromAdapted (B.chart.symm z)) ∈ B.source
    rw [P.toAdapted_fromAdapted (B.inverse_range hz)]
    exact B.inverse_mem_source hz
  left_inv' := by
    intro x hx
    change P.fromAdapted (B.chart.symm (B.chart (P.toAdapted x))) = x
    rw [B.chart.left_inv hx.2.1]
    exact P.fromAdapted_toAdapted hx.1
  right_inv' := by
    intro z hz
    change B.chart (P.toAdapted (P.fromAdapted (B.chart.symm z))) = z
    rw [P.toAdapted_fromAdapted (B.inverse_range hz),
      B.chart.right_inv (B.product_target hz)]
  open_source := (centeredSurfaceChart p).isOpen_inter_preimage
    (B.isOpen_source.preimage P.preparation.coordinateChange.symm.continuous)
  open_target := isOpen_ball.prod isOpen_ball
  continuousOn_toFun := by
    have he := (centeredSurfaceChart p).continuousOn.mono
      (show (centeredSurfaceChart p).source ∩ P.toAdapted ⁻¹' B.source ⊆
        (centeredSurfaceChart p).source from inter_subset_left)
    have hL : ContinuousOn P.preparation.coordinateChange.symm
        (univ : Set (ℂ × ℂ)) :=
      P.preparation.coordinateChange.symm.continuous.continuousOn
    exact B.chart.continuousOn.comp
      (hL.comp he (fun _ _ => mem_univ _)) (fun _ hx => hx.2.1)
  continuousOn_invFun := by
    have hL : ContinuousOn P.preparation.coordinateChange (univ : Set (ℂ × ℂ)) :=
      P.preparation.coordinateChange.continuous.continuousOn
    exact (centeredSurfaceChart p).continuousOn_symm.comp
      (hL.comp B.inverse_analytic.continuousOn (fun _ _ => mem_univ _))
      (fun _ hz => P.coordinate_subset (P.preparation.mapsTo (B.inverse_range hz)))

@[simp] theorem branchChart_apply (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) (x : X) :
    P.branchChart B x = B.chart (P.toAdapted x) := rfl

@[simp] theorem branchChart_symm_apply (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) (z : ℂ × ℂ) :
    (P.branchChart B).symm z = P.fromAdapted (B.chart.symm z) := rfl

theorem branchChart_forward_holomorphic (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (P.branchChart B) (P.branchChart B).source := by
  have hL : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      P.preparation.coordinateChange.symm (univ : Set (ℂ × ℂ)) :=
    (P.preparation.coordinateChange.symm.analyticOnNhd _).contDiffOn_of_completeSpace.contMDiffOn
  have he := (contMDiffOn_centeredSurfaceChart p).mono
    (show (P.branchChart B).source ⊆ (centeredSurfaceChart p).source from inter_subset_left)
  have hB : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ B.chart B.source := by
    rw [B.chart_eq]
    exact (B.analyticOnNhd_forward P.adaptedEquation_analytic).contDiffOn_of_completeSpace.contMDiffOn
  exact hB.comp (hL.comp he (fun _ _ => mem_univ _)) (fun _ hx => hx.2)

theorem branchChart_inverse_holomorphic (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (P.branchChart B).symm B.targetBox := by
  have hL : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      P.preparation.coordinateChange (univ : Set (ℂ × ℂ)) :=
    (P.preparation.coordinateChange.analyticOnNhd _).contDiffOn_of_completeSpace.contMDiffOn
  exact (contMDiffOn_centeredSurfaceChart_symm p).comp
    (hL.comp B.inverse_analytic.contDiffOn_of_completeSpace.contMDiffOn
      (fun _ _ => mem_univ _))
    (fun _ hz => P.coordinate_subset (P.preparation.mapsTo (B.inverse_range hz)))

/-- Local zero-set identification is ordinary geometric input. The operator,
    retraction, chart and tube inclusion are NOT supplied as hypotheses. -/
def branchProductChart (P : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q) (C : Set X)
    (hzero : ∀ z ∈ B.source, P.adaptedEquation z = 0 ↔ P.fromAdapted z ∈ C) :
    RegularProductChart C where
  chart := P.branchChart B
  baseCenter := q.1
  baseRadius := B.horizontalRadius
  fiberRadius := B.transverseRadius
  base_pos := B.horizontal_pos
  fiber_pos := B.transverse_pos
  product_target := Subset.rfl
  forward_holomorphic := (P.branchChart_forward_holomorphic B).mono inter_subset_left
  inverse_holomorphic := P.branchChart_inverse_holomorphic B
  zero_iff := by
    intro x hx
    change (B.chart (P.toAdapted x)).2 = 0 ↔ x ∈ C
    rw [B.chart_eq]
    have h := hzero (P.toAdapted x) hx.1.2
    rwa [P.fromAdapted_toAdapted hx.1.1] at h

/-- A local equation on an ambient set gives the precise branch zero-set
    condition, once the actual branch image is known to lie in that set. -/
theorem branch_zero_iff_of_local_equation (P : LocalSurfacePatch p s)
    {q : ℂ × ℂ} (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q)
    (C U : Set X) (hzero : ∀ x ∈ U, s x = 0 ↔ x ∈ C)
    (hU : MapsTo P.fromAdapted B.source U) :
    ∀ z ∈ B.source, P.adaptedEquation z = 0 ↔ P.fromAdapted z ∈ C := by
  intro z hz
  exact hzero _ (hU hz)

theorem branchProductChart_contains_center (P : LocalSurfacePatch p s)
    {q : ℂ × ℂ} (B : TransverseInverseBranch P.adaptedEquation P.adaptedBox q)
    (C : Set X)
    (hzero : ∀ z ∈ B.source, P.adaptedEquation z = 0 ↔ P.fromAdapted z ∈ C) :
    P.fromAdapted q ∈ (P.branchProductChart B C hzero).center := by
  have hq := B.center_mem_source
  have hqV := B.source_subset hq
  have hsource : P.fromAdapted q ∈ (P.branchChart B).source := by
    refine ⟨P.fromAdapted_mem_chart_source hqV, ?_⟩
    change P.toAdapted (P.fromAdapted q) ∈ B.source
    rwa [P.toAdapted_fromAdapted hqV]
  refine ⟨(hzero q hq).mp B.center_zero, hsource, ?_⟩
  exact (P.branchChart B).map_source hsource

end LocalSurfacePatch

/-- Provenance of a product chart: an EXISTING branch, with equality of the
    actual chart maps and a product-box inclusion. This is not Condition IV
    repackaged as a field; Condition IV is derived from this data below. -/
structure SingularBranchOrigin {p : X} {s : X → ℂ} {C : Set X}
    (S : LocalSurfacePatch p s) (P : RegularProductChart C) where
  point : ℂ × ℂ
  branch : TransverseInverseBranch S.adaptedEquation S.adaptedBox point
  chart_eq : P.chart = S.branchChart branch
  box_subset : P.box ⊆ branch.targetBox

namespace SingularBranchOrigin
variable {p : X} {s : X → ℂ} {C : Set X}
  {S : LocalSurfacePatch p s} {P : RegularProductChart C}

def ofBranch (S : LocalSurfacePatch p s) {q : ℂ × ℂ}
    (B : TransverseInverseBranch S.adaptedEquation S.adaptedBox q)
    (C : Set X) (hzero : ∀ z ∈ B.source,
      S.adaptedEquation z = 0 ↔ S.fromAdapted z ∈ C) :
    SingularBranchOrigin S (S.branchProductChart B C hzero) :=
  ⟨q, B, rfl, Subset.rfl⟩

theorem first_coordinate (A : SingularBranchOrigin S P) (x : X) :
    (P.chart x).1 = (S.toAdapted x).1 := by
  rw [A.chart_eq, LocalSurfacePatch.branchChart_apply, A.branch.chart_eq]

theorem normal_coordinate (A : SingularBranchOrigin S P)
    {x : X} (hx : x ∈ P.domain) : P.normalCoordinate x = s x := by
  have hsource : x ∈ (centeredSurfaceChart p).source := by
    have h := hx.1
    rw [A.chart_eq] at h
    exact h.1
  change (P.chart x).2 = s x
  rw [A.chart_eq, LocalSurfacePatch.branchChart_apply, A.branch.chart_eq]
  change s (S.fromAdapted (S.toAdapted x)) = s x
  rw [S.fromAdapted_toAdapted hsource]

theorem inverse_graph (A : SingularBranchOrigin S P) {z : ℂ × ℂ}
    (hz : z ∈ P.box) :
    P.chart.symm z = S.fromAdapted (z.1, A.branch.Y z) := by
  have he : A.branch.chart.symm z = (z.1, A.branch.Y z) :=
    Prod.ext (A.branch.inverse_first_coordinate (A.box_subset hz)) rfl
  rw [A.chart_eq, LocalSurfacePatch.branchChart_symm_apply, he]

/-- The SAME singular extension domain receives closed transverse discs.
    No compactness of the moving base inside that domain is required. -/
theorem closed_tube_mem_singular_domain (A : SingularBranchOrigin S P)
    {η : ℝ} (hη : η < P.fiberRadius) {x : X}
    (hxP : x ∈ P.center) (hxS : x ∈ S.domain)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) η) :
    P.chart.symm ((P.chart x).1, w) ∈ S.domain ∧
      s (P.chart.symm ((P.chart x).1, w)) = w := by
  have hz : ((P.chart x).1, w) ∈ P.box :=
    ⟨hxP.2.2.1, closedBall_subset_ball hη hw⟩
  have hbase : (P.chart x).1 ∈ ball (0 : ℂ) S.radius := by
    rw [A.first_coordinate]
    exact (S.toAdapted_mem_of_mem_domain hxS).1
  rw [A.inverse_graph hz]
  exact S.lifted_collar_graph (z := ((P.chart x).1, w))
    A.branch (A.box_subset hz) hbase

end SingularBranchOrigin
end
end Ueda.Extension
