module
public import UedaTypeLinearization.Background.MontelEquicontinuity
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences

/-! Ascoli applied to the proved local bound: a bounded holomorphic
sequence has a uniformly convergent subsequence on each fixed compact
subset of its domain. This is a proved step toward C11, not the complete
surface Montel theorem or the holomorphicity of a global limit. -/

@[expose] public section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
namespace Ueda
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_bounded_equicontinuous_subsequence
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : ℕ → K → ℂ) (hf : ∀ n, Continuous (f n))
    (M : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ M) (hequi : Equicontinuous f) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : K → ℂ, Continuous a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : K, ‖f (s n) x - a x‖ ≤ ε := by
  let F : ℕ → (K →ᵇ ℂ) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨f n, hf n⟩
  have hrange : Equicontinuous (fun a : range F => (a.val : K → ℂ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hequi x) ε hε] with y hy
    intro a
    obtain ⟨n, hn⟩ := a.property
    simpa [← hn, F] using hy n
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℂ) M) (isCompact_closedBall _ _) (range F)
    (fun a x ha => by
      obtain ⟨n, rfl⟩ := ha
      simpa [F, mem_closedBall, dist_zero_right] using hb n x) hrange
  obtain ⟨a, _, s, hs, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨s, hs, a, a.continuous, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x
  have hd := (BoundedContinuousFunction.dist_coe_le_dist x).trans (hN n hn).le
  simpa [F, Function.comp_def, dist_eq_norm] using hd

theorem bounded_holomorphic_compact_subsequence
    (U : Set E) (hU : IsOpen U) (f : ℕ → E → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n z, z ∈ U → ‖f n z‖ ≤ M)
    (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : K → ℂ, Continuous a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : K, ‖f (s n) x - a x‖ ≤ ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply compact_bounded_equicontinuous_subsequence (fun n (x : K) => f n x)
    (fun n => ((hf n).continuousOn.mono hKU).domRestrict) M
    (fun n x => hb n x (hKU x.property))
  intro x
  have he := bounded_holomorphic_equicontinuousAt U hU f hf M hM hb (hKU x.property)
  rw [Metric.equicontinuousAt_iff] at he ⊢
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := he ε hε
  exact ⟨δ, hδ, fun y hy n => hh y hy n⟩

end
end Ueda
