module
public import UedaTypeLinearization.Coherence.CenteredIdealEquation

/-! At a principal full-ideal stalk in a smooth surface, a vanishing function
with nonzero transverse derivative generates the full ideal. Factoriality
provides a generator at the one stalk; the derivative makes the multiplier
a unit. Neither Oka theorem nor an already uniform defining equation is used. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem generates_of_transverse_derivative_of_principal (C : Set X)
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (hzero : ∀ q ∈ C ∩ V, f q = 0)
    (p : X) (hpC : p ∈ C) (hpV : p ∈ V)
    (hlocal : LocalAnalyticPresentation C p)
    (hprincipal : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrincipal)
    (e : OpenPartialHomeomorph X (ℂ × ℂ)) (hpe : p ∈ e.source)
    (hei : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ e.symm e.target)
    (hd : deriv (fun t => f (e.symm ((e p).1, t))) (e p).2 ≠ 0) :
    Ideal.span {Main.scalarPointGerm V hV f hf p hpV} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
  obtain ⟨D⟩ := exists_centeredEquation_of_principal C p hlocal hprincipal
  let U := D.domain ∩ V
  have hU : IsOpen U := D.isOpen.inter hV
  have hpU : p ∈ U := ⟨D.point_mem, hpV⟩
  have hgU := D.holomorphic.mono (show U ⊆ D.domain from inter_subset_left)
  have hfU := hf.mono (show U ⊆ V from inter_subset_right)
  have hgenU : Ideal.span {Main.scalarPointGerm U hU D.func hgU p hpU} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
    rw [Main.scalarPointGerm_restrict D.domain U D.isOpen hU inter_subset_left
      D.func D.holomorphic p hpU]
    exact D.center_generates
  have hmem := scalarPointGerm_mem_center_of_vanishing_anywhere C U hU f hfU
    (fun q hq => hzero q ⟨hq.1, hq.2.2⟩) p hpU
  obtain ⟨W, a, hW, hpW, hWU, ha, hfactor⟩ := exists_local_factor_of_center_power
    C U hU D.func f hgU hfU p hpU hgenU 1 (by simpa only [pow_one] using hmem)
  have hg0 : D.func p = 0 := (D.zero_iff p D.point_mem).mpr hpC
  let T := e.target ∩ e.symm ⁻¹' W
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hW
  have hepT : e p ∈ T := ⟨e.map_source hpe, by simpa only [mem_preimage, e.left_inv hpe] using hpW⟩
  have hgchart : ContDiffOn ℂ ∞ (fun z => D.func (e.symm z)) T :=
    (D.holomorphic.comp (hei.mono inter_subset_left) (fun _ hz => (hWU hz.2).1)).contDiffOn
  have hachart : ContDiffOn ℂ ∞ (fun z => a (e.symm z)) T :=
    (ha.comp (hei.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hline : DifferentiableAt ℂ (fun t : ℂ => ((e p).1, t)) (e p).2 :=
    (differentiableAt_const ((e p).1)).prodMk differentiableAt_id
  have hgl := ((hgchart.contDiffAt (hT.mem_nhds hepT)).differentiableAt (by simp)).comp
    (e p).2 hline
  have hal := ((hachart.contDiffAt (hT.mem_nhds hepT)).differentiableAt (by simp)).comp
    (e p).2 hline
  have heq : (fun t => f (e.symm ((e p).1, t))) =ᶠ[𝓝 (e p).2]
      (fun t => D.func (e.symm ((e p).1, t)) * a (e.symm ((e p).1, t))) := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds (hT.mem_nhds hepT)] with t ht
    simpa only [pow_one] using hfactor ht.2
  have ha0 : a p ≠ 0 := by
    intro hap
    apply hd
    have he := ((hgl.hasDerivAt.mul hal.hasDerivAt).congr_of_eventuallyEq heq).deriv
    simpa only [Function.comp_def, Prod.mk.eta, e.left_inv hpe, hg0, hap,
      mul_zero, zero_mul, add_zero] using he
  let b := Main.scalarPointGerm W hW a ha p hpW
  have hb : IsUnit b := isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, ℂ × ℂ) p b ha0
  have he : Main.scalarPointGerm V hV f hf p hpV =
      Main.scalarPointGerm U hU D.func hgU p hpU * b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({p} : Set X), f x = D.func x * a x
    rw [nhdsSet_singleton]
    filter_upwards [hW.mem_nhds hpW] with x hx
    simpa only [pow_one] using hfactor hx
  rw [he]
  rw [Ideal.span_singleton_mul_right_unit hb]
  exact hgenU

end
end Ueda.Oka
