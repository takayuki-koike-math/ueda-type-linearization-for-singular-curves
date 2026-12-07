module
public import UedaTypeLinearization.Coherence.SurfaceStalkDichotomy
public import UedaTypeLinearization.Coherence.CenteredIdealEquation

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem nonzero_radical_generator_reduced (C : Set X)
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V)
    (p : X) (hp : p ∈ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV f hf p hp} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p)
    (hne : Main.scalarPointGerm V hV f hf p hp ≠ 0) :
    Extension.NoRepeatedAnalyticFactorAt (Extension.surfaceEquationInChart p f) 0 := by
  intro g h hg hh hfactor
  let e := Extension.centeredSurfaceChart p
  have hpe : p ∈ e.source := Extension.centeredSurfaceChart_center_mem_source p
  let G := centeredChartAnalyticGerm p g hg
  let H := centeredChartAnalyticGerm p h hh
  let F := Main.scalarPointGerm V hV f hf p hp
  have hfac : F = G ^ 2 * H := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ q in 𝓝ˢ ({p} : Set X), f q = g (e q) ^ 2 * h (e q)
    rw [nhdsSet_singleton]
    have hevent := hfactor.comp_tendsto (show Tendsto e (𝓝 p) (𝓝 (0 : ℂ × ℂ)) by
      simpa only [e, Extension.centeredSurfaceChart_center] using (e.continuousAt hpe).tendsto)
    filter_upwards [hevent, e.open_source.mem_nhds hpe] with q hq hqe
    change f (e.symm (e q)) = g (e q) ^ 2 * h (e q) at hq
    simpa only [e.left_inv hqe] using hq
  have hrad : (Ideal.span ({F} : Set (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {p}))).IsRadical := by
    rw [show Ideal.span {F} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p from hgen]
    exact centerStalkIdeal_isRadical C p
  have hu := isUnit_square_factor_of_radical_principal F G H
    hne hrad hfac
  have hv := (hu.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) p (mem_singleton p))).ne_zero
  change g (Extension.centeredSurfaceChart p p) ≠ 0 at hv
  simpa only [Extension.centeredSurfaceChart_center] using hv

end
end Ueda.Oka
