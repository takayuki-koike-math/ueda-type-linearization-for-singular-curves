module
public import UedaTypeLinearization.Background.HolomorphicUniformLimit
public import UedaTypeLinearization.Background.SurfaceMontelGlobalLimit
public import UedaTypeLinearization.Background.ReducedCurveMontel

/-! The original C11 is now a theorem: global common extraction followed
by holomorphicity of the locally uniform limit in actual surface charts. -/
@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem surface_holomorphic_locally_uniform_limit
    {V : Set X} (hV : IsOpen V) {f : ℕ → X → ℂ} {a : X → ℂ}
    (hf : ∀ n, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f n) V)
    (hlim : TendstoLocallyUniformlyOn f a atTop V) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a V := by
  intro x hx
  let e := Extension.centeredSurfaceChart x
  let D := e.target ∩ e.symm ⁻¹' V
  have hsrc : x ∈ e.source := Extension.centeredSurfaceChart_center_mem_source x
  have hD : IsOpen D := e.isOpen_inter_preimage_symm hV
  have hxD : e x ∈ D := ⟨e.map_source hsrc, by simpa only [mem_preimage, e.left_inv hsrc] using hx⟩
  have hg : ∀ n, ContDiffOn ℂ ∞ (f n ∘ e.symm) D := by
    intro n
    exact ((hf n).comp ((Extension.contMDiffOn_centeredSurfaceChart_symm x).mono
      inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hla := hlim.comp (t := D) e.symm (fun _ hz => hz.2)
    (e.continuousOn_symm.mono (show D ⊆ e.target from inter_subset_left))
  have hcoord := holomorphic_locally_uniform_limit_contDiff hD hg hla
  have hcoordM : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (a ∘ e.symm) D :=
    contMDiffOn_iff_contDiffOn.mpr hcoord
  have hback := (hcoordM.contMDiffAt (hD.mem_nhds hxD)).comp x
    ((Extension.contMDiffOn_centeredSurfaceChart x).contMDiffAt (e.open_source.mem_nhds hsrc))
  have heq : a =ᶠ[𝓝 x] (a ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hsrc] with y hy
    simp only [Function.comp_apply, e.left_inv hy]
  exact (hback.congr_of_eventuallyEq heq).contMDiffWithinAt

theorem Background.surfaceMontel_proved : Background.SurfaceMontel X := by
  intro J _ V hV hcompact f hf M hM hb
  obtain ⟨s, hs, a, _, hlocal, hlim⟩ := bounded_surface_holomorphic_global_subsequence
    V hV hcompact f hf M hM hb
  exact ⟨s, hs, a, fun j => surface_holomorphic_locally_uniform_limit (hV j)
    (fun n => hf (s n) j) (hlocal j), hlim⟩

end
end Ueda
