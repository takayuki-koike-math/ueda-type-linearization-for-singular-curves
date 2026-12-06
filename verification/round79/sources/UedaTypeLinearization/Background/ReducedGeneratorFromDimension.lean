module
public import UedaTypeLinearization.Background.ReducedCurveGeometry
public import UedaTypeLinearization.CoverConstruction.ConormalLocalAgreement
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Radicality and a local-ring calculation replace the manuscript-specific
reduced-generator input. The sole new external input in this alternative
interface is the dimension of the ambient holomorphic point ring. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section

theorem isUnit_square_factor_of_radical_principal
    {R : Type*} [CommRing R] [IsLocalRing R]
    (f g h : R) (hf : f ≠ 0) (hI : (Ideal.span ({f} : Set R)).IsRadical)
    (hfactor : f = g ^ 2 * h) : IsUnit g := by
  let I : Ideal R := Ideal.span {f}
  have hgh : g * h ∈ I := by
    apply hI
    refine ⟨2, ?_⟩
    have he : (g * h) ^ 2 = f * h := by rw [hfactor]; ring
    rw [he]
    exact I.mul_mem_right h (Ideal.subset_span (mem_singleton f))
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hgh
  have hz : (1 - g * a) * (g * h) = 0 := by
    calc
      (1 - g * a) * (g * h) = g * h - (g ^ 2 * h) * a := by ring
      _ = 0 := by rw [← hfactor, ← ha]; ring
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (g * a) with hu | hu
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    exact isUnit_iff_exists_inv.mpr ⟨a * v, by simpa only [mul_assoc] using hv⟩
  · obtain ⟨u, hu⟩ := hu
    have hgh0 : g * h = 0 := by
      calc
        g * h = (↑(u⁻¹) : R) * ((1 - g * a) * (g * h)) := by rw [← hu]; simp
        _ = 0 := by rw [hz, mul_zero]
    apply (hf _).elim
    calc
      f = g * (g * h) := by rw [hfactor]; ring
      _ = 0 := by rw [hgh0, mul_zero]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem centerStalkIdeal_isRadical (C : Set X) (p : X) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsRadical := by
  intro f hf
  obtain ⟨n, hn⟩ := hf
  obtain ⟨g, hg, _⟩ := f.property
  have hpow : ((fun x => g x ^ n) : Germ (𝓝ˢ ({p} : Set X)) ℂ) = (f ^ n).val := by
    change (g : Germ (𝓝ˢ ({p} : Set X)) ℂ) ^ n = f.val ^ n
    rw [hg]
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p f g hg).mpr
  filter_upwards [(mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p
    (f ^ n) (fun x => g x ^ n) hpow).mp hn] with q hq
  exact eq_zero_of_pow_eq_zero hq

namespace Background
/-- A standard ambient local-algebra fact, explicitly retained as an external
input. This says nothing about curves, Ueda estimates, covers, or cocycles. -/
def SurfacePointKrullDimensionTwo (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] : Prop :=
  ∀ p : X, ringKrullDim ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {p}) = 2
end Background

theorem curve_generator_ne_zero_of_dimension
    (hDim : Background.SurfacePointKrullDimensionTwo X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ C ∩ V)
    (hgen : Ideal.span {Main.scalarPointGerm V hV f hf p hp.2} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p) :
    Main.scalarPointGerm V hV f hf p hp.2 ≠ 0 := by
  intro hz
  have hI : centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p = ⊥ := by
    rw [← hgen, hz]; simp
  have hd := hC.dimension_one p hp.1
  rw [hI, (RingEquiv.quotientBot _).ringKrullDim, hDim p] at hd
  norm_num at hd

def centeredChartAnalyticGerm (p : X) (g : ℂ × ℂ → ℂ) (hg : AnalyticAt ℂ g 0) :
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) {p} :=
  HolomorphicAlong.ofFun 𝓘(ℂ, ℂ × ℂ) (fun x => g (Extension.centeredSurfaceChart p x)) (by
    rw [nhdsSet_singleton]
    let e := Extension.centeredSurfaceChart p
    have hp : p ∈ e.source := Extension.centeredSurfaceChart_center_mem_source p
    have hAg : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ g (e q) :=
      (e.continuousAt hp).tendsto.eventually (by
        simpa only [e, Extension.centeredSurfaceChart_center] using hg.eventually_analyticAt)
    filter_upwards [hAg, e.open_source.mem_nhds hp] with q hq hqe
    exact hq.contDiffAt.contMDiffAt.comp q
      ((Extension.contMDiffOn_centeredSurfaceChart p).contMDiffAt
        (e.open_source.mem_nhds hqe)))

theorem Background.reducedCurveGeneratorsReduced_of_dimension
    (hDim : Background.SurfacePointKrullDimensionTwo X) :
    Background.ReducedCurveGeneratorsReduced X := by
  intro C hC V hV f hf p hp hgen g h hg hh hfactor
  let e := Extension.centeredSurfaceChart p
  have hpe : p ∈ e.source := Extension.centeredSurfaceChart_center_mem_source p
  let G := centeredChartAnalyticGerm p g hg
  let H := centeredChartAnalyticGerm p h hh
  let F := Main.scalarPointGerm V hV f hf p hp.2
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
    (curve_generator_ne_zero_of_dimension hDim C hC V hV f hf p hp hgen) hrad hfac
  have hv := (hu.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) p (mem_singleton p))).ne_zero
  change g (Extension.centeredSurfaceChart p p) ≠ 0 at hv
  simpa only [Extension.centeredSurfaceChart_center] using hv

end
end Ueda
