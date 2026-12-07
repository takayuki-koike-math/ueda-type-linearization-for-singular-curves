module
public import UedaTypeLinearization.Normalization.FiniteDiscResolution
public import UedaTypeLinearization.Oka.CurveLocalEquations

/-! Prepared normalization models in arbitrarily small actual surface
neighborhoods. Their existence uses proved preparation and local factoriality. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Extension
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

structure SurfaceModel (C : Set X) (p : X) where
  ambient : Set X
  isOpen : IsOpen ambient
  point_mem : p ∈ ambient
  equation : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ equation ambient
  zero_iff : ∀ q ∈ ambient, equation q = 0 ↔ q ∈ C
  model : PreparedModel (surfaceEquationInChart p equation) (surfaceChartDomain p ambient)

theorem exists_surfaceModel_within (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : X) (hp : p ∈ C) (V : Set X) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ S : SurfaceModel C p, S.ambient ⊆ V := by
  obtain ⟨D⟩ := Oka.exists_centeredCurveEquation C hC p hp
  let A := D.domain ∩ V
  have hA : IsOpen A := D.isOpen.inter hV
  have hpA : p ∈ A := ⟨D.point_mem, hpV⟩
  have hf := D.holomorphic.mono (show A ⊆ D.domain from inter_subset_left)
  let Ω := surfaceChartDomain p A
  let s := surfaceEquationInChart p D.func
  have hs : AnalyticOnNhd ℂ s Ω := Geometry.analytic_surfaceEquation
    Background.planeHolomorphicAnalytic_proved p A hA D.func hf
  have hs0 : s 0 = 0 := by
    change D.func ((centeredSurfaceChart p).symm 0) = 0
    rw [centeredSurfaceChart_inverse_zero]
    exact (D.zero_iff p D.point_mem).mpr hp
  have hred : NoRepeatedAnalyticFactorAt s 0 :=
    Background.reducedCurveGeneratorsReduced_of_dimension
      (Background.surfacePointKrullDimensionTwo_unconditional X) C hC
      D.domain D.isOpen D.func D.holomorphic p ⟨hp, D.point_mem⟩ D.center_generates
  obtain ⟨M⟩ := exists_preparedModel Ω (isOpen_surfaceChartDomain p hA)
    (zero_mem_surfaceChartDomain p hpA) s hs hs0 hred
  exact ⟨⟨A, hA, hpA, D.func, hf, fun q hq => D.zero_iff q hq.1, M⟩, inter_subset_right⟩

namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

def chart : OpenPartialHomeomorph X (ℂ × ℂ) :=
  (centeredSurfaceChart p).trans S.model.preparation.coordinateChange.symm.toHomeomorph.toOpenPartialHomeomorph

def domain : Set X := S.chart.source ∩ S.chart ⁻¹'
  planePolydisc S.model.radius S.model.preparation.fiberRadius

theorem domain_open : IsOpen S.domain := S.chart.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)

theorem chart_center : S.chart p = 0 := by
  change S.model.preparation.coordinateChange.symm (centeredSurfaceChart p p) = 0
  rw [centeredSurfaceChart_center, map_zero]

theorem center_mem_domain : p ∈ S.domain := by
  refine ⟨⟨centeredSurfaceChart_center_mem_source p, mem_univ _⟩, ?_⟩
  change S.chart p ∈ planePolydisc S.model.radius S.model.preparation.fiberRadius
  rw [S.chart_center]
  exact ⟨mem_ball_self S.model.radius_pos, mem_ball_self S.model.preparation.fiberRadius_pos⟩

theorem chart_in_preparation (q : X) (hq : q ∈ S.domain) :
    S.chart q ∈ planePolydisc S.model.preparation.baseRadius S.model.preparation.fiberRadius :=
  ⟨ball_subset_ball S.model.radius_lt.le hq.2.1, hq.2.2⟩

theorem equation_chart (q : X) (hq : q ∈ S.chart.source) :
    surfaceEquationInChart p S.equation (S.model.preparation.coordinateChange (S.chart q)) =
      S.equation q := by
  change S.equation ((centeredSurfaceChart p).symm
    (S.model.preparation.coordinateChange (S.model.preparation.coordinateChange.symm
      (centeredSurfaceChart p q)))) = S.equation q
  rw [S.model.preparation.coordinateChange.apply_symm_apply, (centeredSurfaceChart p).left_inv hq.1]

theorem domain_subset : S.domain ⊆ S.ambient := by
  intro q hq
  have h := (S.model.preparation.mapsTo (S.chart_in_preparation q hq)).2
  change (centeredSurfaceChart p).symm
    (S.model.preparation.coordinateChange (S.model.preparation.coordinateChange.symm
      (centeredSurfaceChart p q))) ∈ S.ambient at h
  rwa [S.model.preparation.coordinateChange.apply_symm_apply, (centeredSurfaceChart p).left_inv hq.1.1] at h

theorem root_mem_target (e : RootSpace S.model.family) : rootPoint e ∈ S.chart.target :=
  ⟨mem_univ _, (S.model.ambient_point e).1.1⟩

theorem inverse_root_mem (e : RootSpace S.model.family) : S.chart.symm (rootPoint e) ∈ C ∩ S.domain := by
  have hD : S.chart.symm (rootPoint e) ∈ S.ambient := (S.model.ambient_point e).1.2
  refine ⟨(S.zero_iff _ hD).mp (S.model.ambient_point e).2, S.chart.map_target (S.root_mem_target e), ?_⟩
  change S.chart (S.chart.symm (rootPoint e)) ∈ planePolydisc S.model.radius S.model.preparation.fiberRadius
  rw [S.chart.right_inv (S.root_mem_target e)]
  exact ⟨e.val.1.property, (S.model.point_mem_preparation e).2⟩

theorem polynomial_zero (q : X) (hq : q ∈ C ∩ S.domain) :
    (coefficientPolynomial S.model.preparation.coefficient (S.model.preparation.degree + 1)
      (S.chart q).1).eval (S.chart q).2 = 0 := by
  have hz := (S.zero_iff q (S.domain_subset hq.2)).mpr hq.1
  rw [← S.equation_chart q hq.2.1,
    S.model.preparation.factorization _ (S.chart_in_preparation q hq.2)] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (S.model.preparation.unit_nonzero _ (S.chart_in_preparation q hq.2))

end SurfaceModel
end
end Ueda.Normalization
