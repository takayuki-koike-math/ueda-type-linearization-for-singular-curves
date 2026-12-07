module
public import UedaTypeLinearization.Coherence.PrincipalDerivativeGeneration
public import UedaTypeLinearization.Coherence.RadicalGeneratorReduced
public import UedaTypeLinearization.Coherence.InteriorIdeal
public import UedaTypeLinearization.Background.ReducedWeierstrassDerived
public import UedaTypeLinearization.Background.SingularLocusFromPreparation

/-! Uniform local defining equations from principal full-ideal stalks.
The zero-stalk case is an interior neighbourhood; otherwise preparation and
the proved resultant argument propagate the generator to all nearby points.
No dimension-one, coherence, normalization or Cartan B premise is used. -/
@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem Oka.uniform_equation_of_principal_stalks (C : Set X)
    (hlocal : ∀ q ∈ C, Oka.LocalAnalyticPresentation C q)
    (hprincipal : ∀ q ∈ C, (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q).IsPrincipal)
    (p : C) : Nonempty (Conormal.DefiningEquationAt (E := ℂ × ℂ) C p) := by
  obtain ⟨D⟩ := Oka.exists_centeredEquation_of_principal C (p : X)
    (hlocal p p.property) (hprincipal p p.property)
  by_cases hz : Main.scalarPointGerm D.domain D.isOpen D.func D.holomorphic
      (p : X) D.point_mem = 0
  · exact D.uniform_of_center_zero p.property hz
  
  let e0 := Extension.centeredSurfaceChart (p : X)
  let Ω := Extension.surfaceChartDomain (p : X) D.domain
  let s := Extension.surfaceEquationInChart (p : X) D.func
  have hΩ : IsOpen Ω := Extension.isOpen_surfaceChartDomain (p : X) D.isOpen
  have h0Ω : (0 : ℂ × ℂ) ∈ Ω := Extension.zero_mem_surfaceChartDomain (p : X) D.point_mem
  have hs : AnalyticOnNhd ℂ s Ω := Geometry.analytic_surfaceEquation
    Background.planeHolomorphicAnalytic_proved (p : X) D.domain D.isOpen D.func D.holomorphic
  have hs0 : s 0 = 0 := by
    change D.func ((Extension.centeredSurfaceChart (p : X)).symm 0) = 0
    rw [Extension.centeredSurfaceChart_inverse_zero]
    exact (D.zero_iff (p : X) D.point_mem).mpr p.property
  have hred : Extension.NoRepeatedAnalyticFactorAt s 0 :=
    Oka.nonzero_radical_generator_reduced C
      D.domain D.isOpen D.func D.holomorphic (p : X) D.point_mem D.center_generates hz
  obtain ⟨Q⟩ := Extension.exists_planePreparation_of_reduced
    Background.planeWeierstrassPreparation_unconditional Ω hΩ h0Ω s hs hs0 hred
  obtain ⟨r, hr, hrR, hregular⟩ := Q.exists_punctured_vertical_regularity
    Background.reducedWeierstrassSimpleFibres_proved hred
  let e := e0.trans Q.coordinateChange.symm.toHomeomorph.toOpenPartialHomeomorph
  let V := Extension.planePolydisc Q.baseRadius Q.fiberRadius
  let U := e.source ∩ e ⁻¹' Extension.planePolydisc r Q.fiberRadius
  have hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target := by
    change ContMDiffOn _ _ _ (fun z => e0.symm (Q.coordinateChange z)) e.target
    exact (Extension.contMDiffOn_centeredSurfaceChart_symm (p : X)).comp
      Q.coordinateChange.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hpe : (p : X) ∈ e.source :=
    ⟨Extension.centeredSurfaceChart_center_mem_source (p : X), mem_univ _⟩
  have hep : e (p : X) = 0 := by
    change Q.coordinateChange.symm (Extension.centeredSurfaceChart (p : X) (p : X)) = 0
    rw [Extension.centeredSurfaceChart_center, map_zero]
  have hpU : (p : X) ∈ U :=
    ⟨hpe, by rw [mem_preimage, hep]; exact ⟨mem_ball_self hr, mem_ball_self Q.fiberRadius_pos⟩⟩
  have hU : IsOpen U := e.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
  have hfunc (q : X) (hq : q ∈ e.source) : s (Q.coordinateChange (e q)) = D.func q := by
    change D.func (e0.symm (Q.coordinateChange (Q.coordinateChange.symm (e0 q)))) = D.func q
    rw [Q.coordinateChange.apply_symm_apply, e0.left_inv hq.1]
  have hUD : U ⊆ D.domain := by
    intro q hq
    have hqV : e q ∈ V := ⟨ball_subset_ball hrR.le hq.2.1, hq.2.2⟩
    have hqD := (Q.mapsTo hqV).2
    change e0.symm (Q.coordinateChange (Q.coordinateChange.symm (e0 q))) ∈ D.domain at hqD
    rwa [Q.coordinateChange.apply_symm_apply, e0.left_inv hq.1.1] at hqD
  have hhol := D.holomorphic.mono hUD
  have hzero : ∀ q ∈ C ∩ U, D.func q = 0 :=
    fun q hq => (D.zero_iff q (hUD hq.2)).mpr hq.1
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, func := D.func,
            holomorphic := hhol, zero_iff := fun q hq => D.zero_iff q (hUD hq),
            generates := ?_ }⟩
  intro q hq
  by_cases hqp : q = (p : X)
  · subst q
    rw [Main.scalarPointGerm_restrict D.domain U D.isOpen hU hUD D.func D.holomorphic
      (p : X) hq.2]
    exact D.center_generates
  · have hne : e q ≠ 0 := by
      intro hz
      apply hqp
      apply e.injOn hq.2.1 hpe
      exact hz.trans hep.symm
    have hsq : s (Q.coordinateChange (e q)) = 0 := by
      rw [hfunc q hq.2.1]
      exact hzero q hq
    have hd := hregular (e q) hq.2.2 hsq hne
    exact Oka.generates_of_transverse_derivative_of_principal C U hU D.func hhol hzero
      q hq.1 hq.2 (hlocal q hq.1) (hprincipal q hq.1) e hq.2.1 hei hd

end
end Ueda
