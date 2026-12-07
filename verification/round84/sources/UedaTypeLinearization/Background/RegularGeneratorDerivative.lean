module
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import UedaTypeLinearization.CoverConstruction.ConormalLocalAgreement

/-! The regular-generator derivative is a consequence of the actual
vanishing ideal and a regular coordinate. Only the already listed
holomorphic-to-analytic input is needed to fill the analytic chart field. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Background
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem regularCurveGeneratorDerivative_of_analytic
    (hAnalytic : PlaneHolomorphicAnalytic) : RegularCurveGeneratorDerivative X := by
  intro C V hV f hf p hp hreg hgen
  obtain ⟨e, hpe, he, hei, hzero⟩ := hreg
  let U := V ∩ e.source
  have hU : IsOpen U := hV.inter e.open_source
  have hpU : p ∈ U := ⟨hp.2, hpe⟩
  have hfU := hf.mono (show U ⊆ V from inter_subset_left)
  have hsnd : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ Prod.snd Set.univ :=
    contDiff_snd.contMDiff.contMDiffOn
  have hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (fun x => (e x).2) U :=
    hsnd.comp (he.mono inter_subset_right)
      (fun _ _ => mem_univ _)
  have hgenU : Ideal.span {Main.scalarPointGerm U hU f hfU p hpU} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
    rw [Main.scalarPointGerm_restrict V U hV hU inter_subset_left f hf p hpU]
    exact hgen
  have hgmem := scalarPointGerm_mem_center_of_vanishing C U hU
    (fun x => (e x).2) hg (fun q hq => (hzero q hq.2.2).mp hq.1) p ⟨hp.1, hpU⟩
  obtain ⟨W, a, hW, hpW, hWU, ha, hfactor⟩ := exists_local_factor_of_center_power
    C U hU f (fun x => (e x).2) hfU hg p hpU hgenU 1 (by simpa using hgmem)
  have hfmem : Main.scalarPointGerm V hV f hf p hp.2 ∈
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
    rw [← hgen]
    exact Ideal.subset_span (mem_singleton _)
  have hf0 : f p = 0 := ((mem_centerStalkIdeal_representative
    𝓘(ℂ, ℂ × ℂ) C p _ f rfl).mp hfmem).self_of_nhdsWithin hp.1
  let D := e.target ∩ e.symm ⁻¹' W
  have hD : IsOpen D := e.isOpen_inter_preimage_symm hW
  have hpD : e p ∈ D := ⟨e.map_source hpe, by simpa only [mem_preimage, e.left_inv hpe] using hpW⟩
  have hfchart : ContDiffOn ℂ ∞ (fun z => f (e.symm z)) D :=
    (hf.comp (hei.mono inter_subset_left) (fun _ hz => (hWU hz.2).1)).contDiffOn
  have hachart : ContDiffOn ℂ ∞ (fun z => a (e.symm z)) D :=
    (ha.comp (hei.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hline : DifferentiableAt ℂ (fun t : ℂ => ((e p).1, t)) (e p).2 :=
    (differentiableAt_const ((e p).1)).prodMk differentiableAt_id
  have hfl := ((hfchart.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)).comp
    (e p).2 hline
  have hal := ((hachart.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)).comp
    (e p).2 hline
  have heq : (fun t : ℂ => t) =ᶠ[𝓝 (e p).2]
      (fun t => f (e.symm ((e p).1, t)) * a (e.symm ((e p).1, t))) := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds (hD.mem_nhds hpD)] with t ht
    have hh := hfactor ht.2
    simpa only [e.right_inv ht.1, pow_one] using hh
  have hv : deriv (fun t => f (e.symm ((e p).1, t))) (e p).2 ≠ 0 := by
    intro hz
    have hd := ((hfl.hasDerivAt.mul hal.hasDerivAt).congr_of_eventuallyEq heq).unique
      (hasDerivAt_id (e p).2)
    simp only [Function.comp_def] at hd
    simp [hz, e.left_inv hpe, hf0] at hd
  exact ⟨{
    index := ()
    chart := e
    coordinateDomain := D
    coordinate_open := hD
    coordinate_subset := inter_subset_left
    point_source := hpe
    point_mem := hpD
    forward_holomorphic := he
    inverse_holomorphic := hei
    equation_analytic := hAnalytic D hD _ hfchart
    maps_to_auxiliary := fun _ hz => (hWU hz.2).1
    vertical_nonzero := hv }⟩

end
end Ueda.Background
