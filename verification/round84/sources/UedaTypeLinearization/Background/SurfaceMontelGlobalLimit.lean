module
public import UedaTypeLinearization.Background.RelcompactDomainExhaustion

/-! Assemble the common compact limits into actual functions on every
relatively compact domain, with convergence on every compact subset. -/
@[expose] public section
open Set Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem bounded_surface_holomorphic_global_subsequence
    {J : Type} [Countable J] (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (hcompact : ∀ j, IsCompact (closure (V j))) (f : ℕ → J → X → ℂ)
    (hf : ∀ n j, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f n j) (V j))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ n j x, x ∈ V j → ‖f n j x‖ ≤ M) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a : J → X → ℂ,
      (∀ j, ContinuousOn (a j) (V j)) ∧
      (∀ j, TendstoLocallyUniformlyOn (fun n => f (s n) j) (a j) atTop (V j)) ∧
      ∀ j K, IsCompact K → K ⊆ V j → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ K, ‖f (s n) j x - a j x‖ ≤ ε := by
  classical
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  let D (j : J) := relcompact_surface_domain_exhaustion (V j) (hV j) (hcompact j)
  let K : J × ℕ → Set X := fun p => Subtype.val '' D p.1 p.2
  have hK (p : J × ℕ) : IsCompact (K p) := (D p.1).isCompact p.2 |>.image continuous_subtypeVal
  have hKV (p : J × ℕ) : K p ⊆ V p.1 := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  obtain ⟨s, hs, b, _, hlim⟩ := bounded_surface_holomorphic_countable_compact_subsequence
    (fun p : J × ℕ => V p.1) (fun p => hV p.1)
    (fun n p => f n p.1) (fun n p => hf n p.1) M hM
    (fun n p x hx => hb n p.1 x hx) K hK hKV
  have hpoint (p : J × ℕ) (x : K p) :
      Tendsto (fun n => f (s n) p.1 x) atTop (𝓝 (b p x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlim p (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    exact (hn x).trans_lt (by linarith)
  have hex : ∀ j x, ∃ a : ℂ,
      x ∈ V j → Tendsto (fun n => f (s n) j x) atTop (𝓝 a) := by
    intro j x
    by_cases hx : x ∈ V j
    · obtain ⟨k, hk⟩ := (D j).exists_mem ⟨x, hx⟩
      have hmem : x ∈ K (j, k) := ⟨⟨x, hx⟩, hk, rfl⟩
      exact ⟨b (j, k) ⟨x, hmem⟩, fun _ => hpoint (j, k) ⟨x, hmem⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose a ha using hex
  have hagree (p : J × ℕ) (x : K p) : b p x = a p.1 x :=
    tendsto_nhds_unique (hpoint p x) (ha p.1 x (hKV p x.property))
  have hglobal : ∀ j L, IsCompact L → L ⊆ V j → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ L, ‖f (s n) j x - a j x‖ ≤ ε := by
    intro j L hL hLV ε hε
    have hpre : IsCompact (Subtype.val ⁻¹' L : Set (V j)) := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      have heq : Subtype.val '' (Subtype.val ⁻¹' L : Set (V j)) = L := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, hLV hx⟩, hx, rfl⟩
      rwa [heq]
    obtain ⟨k, hk⟩ := (D j).exists_superset_of_isCompact hpre
    have hLK : L ⊆ K (j, k) := by
      intro x hx
      exact ⟨⟨x, hLV hx⟩, hk hx, rfl⟩
    filter_upwards [hlim (j, k) ε hε] with n hn
    intro x hx
    have h := hn ⟨x, hLK hx⟩
    rwa [hagree (j, k) ⟨x, hLK hx⟩] at h
  have hlu (j : J) : TendstoLocallyUniformlyOn (fun n => f (s n) j) (a j) atTop (V j) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hV j)]
    intro L hLV hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hglobal j L hL hLV (ε / 2) (half_pos hε)] with n hn
    intro x hx
    rw [dist_eq_norm, norm_sub_rev]
    exact (hn x hx).trans_lt (by linarith)
  exact ⟨s, hs, a, fun j => (hlu j).continuousOn
    (Filter.Eventually.of_forall (fun n => (hf (s n) j).continuousOn)).frequently, hlu, hglobal⟩

end
end Ueda
