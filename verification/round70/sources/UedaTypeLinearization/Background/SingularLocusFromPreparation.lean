module
public import UedaTypeLinearization.Background.RegularLocusFromCoordinates
public import UedaTypeLinearization.Background.PreparedRegularPuncture
public import UedaTypeLinearization.Background.ReducedGeneratorFromDimension
public import UedaTypeLinearization.CoverConstruction.GeometricFramedEquations

/-! C08 follows from already registered preparation, generic simple fibres,
analyticity, local Cartier equations and ambient dimension two. No new
external fact about the singular locus is requested. -/
@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem Background.reducedCurveSingularLocus_of_preparation
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hSimple : Background.ReducedWeierstrassSimpleFibres)
    (hAna : Background.PlaneHolomorphicAnalytic)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hDim : Background.SurfacePointKrullDimensionTwo X) :
    Background.ReducedCurveSingularLocus X := by
  intro C hC
  refine ⟨Geometry.isClosed_singularSet C hC.isClosed, ?_⟩
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro p hp
  obtain ⟨D⟩ := hCartier C hC ⟨p, hp.1⟩
  let e0 := Extension.centeredSurfaceChart p
  let Ω := Extension.surfaceChartDomain p D.domain
  let s := Extension.surfaceEquationInChart p D.func
  have hΩ : IsOpen Ω := Extension.isOpen_surfaceChartDomain p D.isOpen
  have h0Ω : (0 : ℂ × ℂ) ∈ Ω := Extension.zero_mem_surfaceChartDomain p D.point_mem
  have hs : AnalyticOnNhd ℂ s Ω := Geometry.analytic_surfaceEquation hAna p
    D.domain D.isOpen D.func D.holomorphic
  have hs0 : s 0 = 0 := by
    change D.func ((Extension.centeredSurfaceChart p).symm 0) = 0
    rw [Extension.centeredSurfaceChart_inverse_zero]
    exact D.vanishes p ⟨hp.1, D.point_mem⟩
  have hred : Extension.NoRepeatedAnalyticFactorAt s 0 :=
    Background.reducedCurveGeneratorsReduced_of_dimension hDim C hC
      D.domain D.isOpen D.func D.holomorphic p ⟨hp.1, D.point_mem⟩
      (D.generates p ⟨hp.1, D.point_mem⟩)
  obtain ⟨Q⟩ := Extension.exists_planePreparation_of_reduced hPrep Ω hΩ h0Ω s hs hs0 hred
  obtain ⟨r, hr, hrR, hregular⟩ := Q.exists_punctured_vertical_regularity hSimple hred
  let e := e0.trans Q.coordinateChange.symm.toHomeomorph.toOpenPartialHomeomorph
  let V := Extension.planePolydisc Q.baseRadius Q.fiberRadius
  let U := e.source ∩ e ⁻¹' Extension.planePolydisc r Q.fiberRadius
  have hV : IsOpen V := isOpen_ball.prod isOpen_ball
  have he : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e e.source := by
    change ContMDiffOn _ _ _ (fun q => Q.coordinateChange.symm (e0 q)) e.source
    exact (Q.coordinateChange.symm.contDiff.contMDiff.contMDiffOn (s := Set.univ)).comp
      ((Extension.contMDiffOn_centeredSurfaceChart p).mono inter_subset_left)
      (fun _ _ => mem_univ _)
  have hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target := by
    change ContMDiffOn _ _ _ (fun z => e0.symm (Q.coordinateChange z)) e.target
    exact (Extension.contMDiffOn_centeredSurfaceChart_symm p).comp
      Q.coordinateChange.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hpe : p ∈ e.source := ⟨Extension.centeredSurfaceChart_center_mem_source p, mem_univ _⟩
  have hep : e p = 0 := by
    change Q.coordinateChange.symm (Extension.centeredSurfaceChart p p) = 0
    rw [Extension.centeredSurfaceChart_center, map_zero]
  have hpU : p ∈ U := ⟨hpe, by rw [mem_preimage, hep]; exact ⟨mem_ball_self hr, mem_ball_self Q.fiberRadius_pos⟩⟩
  have hU : IsOpen U := e.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
  have hfunc (q : X) (hq : q ∈ e.source) : s (Q.coordinateChange (e q)) = D.func q := by
    change D.func (e0.symm (Q.coordinateChange (Q.coordinateChange.symm (e0 q)))) = D.func q
    rw [Q.coordinateChange.apply_symm_apply, e0.left_inv hq.1]
  have hzero : ∀ q ∈ e.source, e q ∈ V → (q ∈ C ↔ s (Q.coordinateChange (e q)) = 0) := by
    intro q hq hqV
    have hqD := (Q.mapsTo hqV).2
    change e0.symm (Q.coordinateChange (Q.coordinateChange.symm (e0 q))) ∈ D.domain at hqD
    rw [Q.coordinateChange.apply_symm_apply, e0.left_inv hq.1] at hqD
    rw [hfunc q hq]
    exact (D.zero_iff q hqD).symm
  refine ⟨U, hU, ?_⟩
  apply Set.Subset.antisymm
  · intro q hq
    by_contra hqp
    have hne : e q ≠ 0 := by
      intro hz
      apply hqp
      apply e.injOn hq.1.1 hpe
      exact hz.trans hep.symm
    have hqV : e q ∈ V := ⟨ball_subset_ball hrR.le hq.1.2.1, hq.1.2.2⟩
    have hsQ : AnalyticOnNhd ℂ (fun z => s (Q.coordinateChange z)) V := Q.equation_analytic hs
    have hsq := (hzero q hq.1.1 hqV).mp hq.2.1
    have hderiv := hregular (e q) hq.1.2 hsq hne
    exact hq.2.2 (Geometry.isRegularAt_of_vertical_deriv C e he hei V hV
      (fun z => s (Q.coordinateChange z)) hsQ hzero q hq.1.1 hqV hq.2.1 hderiv)
  · intro q hq
    rcases hq with rfl
    exact ⟨hpU, hp⟩

end
end Ueda
