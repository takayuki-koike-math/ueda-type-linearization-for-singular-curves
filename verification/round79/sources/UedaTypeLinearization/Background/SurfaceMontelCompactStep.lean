module
public import UedaTypeLinearization.Background.MontelCompactSubsequence
public import UedaTypeLinearization.CoverConstruction.CenteredChartExtension

/-! Transport the Cauchy-type estimate and Ascoli step to the actual
surface used by C11. Only a fixed compact subset is selected here;
neither a global holomorphic limit nor full C11 is claimed. -/

@[expose] public section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem bounded_surface_holomorphic_equicontinuousAt
    {ι : Type*} (V : Set X) (hV : IsOpen V) (f : ι → X → ℂ)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ i x, x ∈ V → ‖f i x‖ ≤ M)
    {x : X} (hx : x ∈ V) : EquicontinuousAt f x := by
  let e := Extension.centeredSurfaceChart x
  let D := e.target ∩ e.symm ⁻¹' V
  have hsrc : x ∈ e.source := Extension.centeredSurfaceChart_center_mem_source x
  have hD : IsOpen D := e.isOpen_inter_preimage_symm hV
  have hxD : e x ∈ D := ⟨e.map_source hsrc, by simpa only [mem_preimage, e.left_inv hsrc] using hx⟩
  have hg : ∀ i, DifferentiableOn ℂ (fun z => f i (e.symm z)) D := by
    intro i
    exact ((hf i).comp ((Extension.contMDiffOn_centeredSurfaceChart_symm x).mono
      inter_subset_left) (fun _ hz => hz.2)).contDiffOn.differentiableOn (by simp)
  have he := bounded_holomorphic_equicontinuousAt D hD
    (fun i z => f i (e.symm z)) hg M hM (fun i z hz => hb i _ hz.2) hxD
  rw [Metric.equicontinuousAt_iff_right] at he ⊢
  intro ε hε
  have hev := (e.continuousAt hsrc).tendsto.eventually (he ε hε)
  filter_upwards [e.open_source.mem_nhds hsrc, hev] with y hy hye
  intro i
  simpa only [e.left_inv hsrc, e.left_inv hy] using hye i

theorem bounded_surface_holomorphic_compact_subsequence
    (V : Set X) (hV : IsOpen V) (f : ℕ → X → ℂ)
    (hf : ∀ n, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f n) V)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ n x, x ∈ V → ‖f n x‖ ≤ M)
    (K : Set X) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : K → ℂ, Continuous a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : K, ‖f (s n) x - a x‖ ≤ ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply compact_bounded_equicontinuous_subsequence (fun n (x : K) => f n x)
    (fun n => ((hf n).continuousOn.mono hKV).domRestrict) M (fun n x => hb n x (hKV x.property))
  intro x
  have he := bounded_surface_holomorphic_equicontinuousAt V hV f hf M hM hb (hKV x.property)
  rw [Metric.equicontinuousAt_iff_right] at he ⊢
  intro ε hε
  exact continuous_subtypeVal.continuousAt.tendsto.eventually (he ε hε)

end
end Ueda
