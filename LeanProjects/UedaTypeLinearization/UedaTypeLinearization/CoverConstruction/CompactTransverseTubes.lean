module

public import UedaTypeLinearization.CoverConstruction.FiniteSeparatedNeighborhoods
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-!
# Compactness supplies transverse tubes and preserves empty intersections

Round13: new, not compiled. The open target domains are FIXED inputs. The
only output to be adjusted is the positive transverse radius. Continuity
is only required at (z,0), so an inverse branch need not extend globally.
Compact zero-section images, not merely disjoint open centers, are what
justify separation. No theorem about a full analytic cover is assumed.
-/

@[expose] public section
open Set Filter Metric
open scoped Topology

namespace Ueda.Cover
noncomputable section

/-- The tube lemma in the exact closed-disc form needed for Condition IV.
The compact set can be empty. The cap is chosen before this radius. -/
theorem exists_closed_transverse_tube
    {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (K : Set B) (hK : IsCompact K) (ψ : B × ℂ → X)
    (hψ : ∀ z ∈ K, ContinuousAt ψ (z, 0))
    (V : Set X) (hV : IsOpen V) (hzero : ∀ z ∈ K, ψ (z, 0) ∈ V)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ η : ℝ, 0 < η ∧ η < cap ∧ MapsTo ψ (K ×ˢ closedBall (0 : ℂ) η) V := by
  have htube : ψ ⁻¹' V ∈ (𝓝ˢ K) ×ˢ 𝓝 (0 : ℂ) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro z hz
    rw [← nhds_prod_eq]
    exact (hψ z hz).preimage_mem_nhds (hV.mem_nhds (hzero z hz))
  obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp htube
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  let η := min r cap / 2
  have hmin : 0 < min r cap := lt_min hr hcap
  have hηr : η < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hηcap : η < cap := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨η, half_pos hmin, hηcap, ?_⟩
  intro z hz
  exact hUW ⟨(subset_of_mem_nhdsSet hU) hz.1, hrW (closedBall_subset_ball hηr hz.2)⟩

/-- Finitely many compact tube constraints have a single strict positive
radius. Neither target sets nor zero sections are changed. -/
theorem exists_finite_closed_transverse_tubes
    {B X I : Type*} [TopologicalSpace B] [TopologicalSpace X] [Fintype I]
    (K : I → Set B) (hK : ∀ i, IsCompact (K i)) (ψ : I → B × ℂ → X)
    (hψ : ∀ i z, z ∈ K i → ContinuousAt (ψ i) (z, 0))
    (V : I → Set X) (hV : ∀ i, IsOpen (V i))
    (hzero : ∀ i z, z ∈ K i → ψ i (z, 0) ∈ V i)
    (cap : I → ℝ) (hcap : ∀ i, 0 < cap i) :
    ∃ η : ℝ, 0 < η ∧ (∀ i, η < cap i) ∧
      ∀ i, MapsTo (ψ i) (K i ×ˢ closedBall (0 : ℂ) η) (V i) := by
  classical
  have hh (i : I) := exists_closed_transverse_tube (K i) (hK i) (ψ i)
    (hψ i) (V i) (hV i) (hzero i) (cap i) (hcap i)
  choose r hr hrcap hmap using hh
  obtain ⟨η, hη, hηr⟩ := exists_common_positive_width r hr
  refine ⟨η, hη, fun i => (hηr i).trans (hrcap i), ?_⟩
  intro i z hz
  exact hmap i ⟨hz.1, closedBall_subset_closedBall (hηr i).le hz.2⟩

/-- Continuous zero-section images of compact base sets are compact. -/
theorem isCompact_zero_section_image
    {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (K : Set B) (hK : IsCompact K) (ψ : B × ℂ → X)
    (hψ : ∀ z ∈ K, ContinuousAt ψ (z, 0)) :
    IsCompact ((fun z => ψ (z, 0)) '' K) := by
  apply hK.image_of_continuousOn
  intro z hz
  have hzero : ContinuousAt (fun w : B => ψ (w, (0 : ℂ))) z :=
    (hψ z hz).comp₂ (g := fun w : B => w) (h := fun _ : B => (0 : ℂ))
      continuousAt_id continuousAt_const
  exact hzero.continuousWithinAt

/-- Disjoint compact zero sections have disjoint CLOSED transverse tubes of
some common positive width. Continuity off the relevant zero section is not
required as a global hypothesis. -/
theorem exists_disjoint_closed_transverse_tubes
    {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
    (K L : Set B) (hK : IsCompact K) (hL : IsCompact L)
    (ψ χ : B × ℂ → X)
    (hψ : ∀ z ∈ K, ContinuousAt ψ (z, 0))
    (hχ : ∀ z ∈ L, ContinuousAt χ (z, 0))
    (hdis : Disjoint ((fun z => ψ (z, 0)) '' K) ((fun z => χ (z, 0)) '' L))
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ η : ℝ, 0 < η ∧ η < cap ∧
      Disjoint (ψ '' (K ×ˢ closedBall (0 : ℂ) η))
        (χ '' (L ×ˢ closedBall (0 : ℂ) η)) := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact
      (isCompact_zero_section_image K hK ψ hψ)
      (isCompact_zero_section_image L hL χ hχ) hdis
  obtain ⟨r, hr, hrcap, hrmap⟩ := exists_closed_transverse_tube K hK ψ hψ U hU
    (fun z hz => hKU (mem_image_of_mem _ hz)) cap hcap
  obtain ⟨t, ht, htcap, htmap⟩ := exists_closed_transverse_tube L hL χ hχ V hV
    (fun z hz => hLV (mem_image_of_mem _ hz)) cap hcap
  refine ⟨min r t, lt_min hr ht, (min_le_left _ _).trans_lt hrcap, ?_⟩
  apply hUV.mono
  · rintro _ ⟨z, hz, rfl⟩
    exact hrmap ⟨hz.1, closedBall_subset_closedBall (min_le_left _ _) hz.2⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact htmap ⟨hz.1, closedBall_subset_closedBall (min_le_right _ _) hz.2⟩

/-- A singular target is kept unchanged. Only the regular transverse width
is selected; the obstacle need not be compact, but must be closed. -/
theorem exists_closed_tube_avoiding_fixed_closed
    {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (K : Set B) (hK : IsCompact K) (ψ : B × ℂ → X)
    (hψ : ∀ z ∈ K, ContinuousAt ψ (z, 0))
    (F : Set X) (hF : IsClosed F)
    (hdis : Disjoint ((fun z => ψ (z, 0)) '' K) F)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ η : ℝ, 0 < η ∧ η < cap ∧
      Disjoint (ψ '' (K ×ˢ closedBall (0 : ℂ) η)) F := by
  obtain ⟨η, hη, hηcap, hmap⟩ := exists_closed_transverse_tube K hK ψ hψ
    Fᶜ hF.isOpen_compl (by
      intro z hz hzF
      exact Set.disjoint_left.mp hdis (mem_image_of_mem _ hz) hzF) cap hcap
  refine ⟨η, hη, hηcap, Set.disjoint_left.mpr ?_⟩
  rintro x ⟨z, hz, rfl⟩ hxF
  exact hmap hz hxF

/-- Simultaneous empty-intersection separation of the regular patches. The
relation specifies precisely which pairs must stay disjoint. -/
theorem exists_finite_disjoint_closed_tubes
    {B X J : Type*} [TopologicalSpace B] [TopologicalSpace X] [T2Space X] [Fintype J]
    (K : J → Set B) (hK : ∀ j, IsCompact (K j)) (ψ : J → B × ℂ → X)
    (hψ : ∀ j z, z ∈ K j → ContinuousAt (ψ j) (z, 0))
    (separate : J → J → Prop)
    (hdis : ∀ i j, separate i j →
      Disjoint ((fun z => ψ i (z, 0)) '' K i) ((fun z => ψ j (z, 0)) '' K j))
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ η : ℝ, 0 < η ∧ η < cap ∧ ∀ i j, separate i j →
      Disjoint (ψ i '' (K i ×ˢ closedBall (0 : ℂ) η))
        (ψ j '' (K j ×ˢ closedBall (0 : ℂ) η)) := by
  classical
  have hh (q : J × J) : ∃ r : ℝ, 0 < r ∧ r < cap ∧ (separate q.1 q.2 →
      Disjoint (ψ q.1 '' (K q.1 ×ˢ closedBall (0 : ℂ) r))
        (ψ q.2 '' (K q.2 ×ˢ closedBall (0 : ℂ) r))) := by
    by_cases hq : separate q.1 q.2
    · obtain ⟨r, hr, hrcap, hrd⟩ := exists_disjoint_closed_transverse_tubes
        (K q.1) (K q.2) (hK q.1) (hK q.2) (ψ q.1) (ψ q.2)
        (hψ q.1) (hψ q.2) (hdis q.1 q.2 hq) cap hcap
      exact ⟨r, hr, hrcap, fun _ => hrd⟩
    · exact ⟨cap / 2, half_pos hcap, half_lt_self hcap, fun h => (hq h).elim⟩
  choose r hr hrcap hrd using hh
  obtain ⟨η, hη, hηr⟩ := exists_common_positive_width r hr
  let η' := min η (cap / 2)
  have hη' : 0 < η' := lt_min hη (half_pos hcap)
  refine ⟨η', hη', (min_le_right _ _).trans_lt (half_lt_self hcap), ?_⟩
  intro i j hij
  have hhij : η' ≤ r (i,j) := (min_le_left _ _).trans (hηr (i,j)).le
  exact (hrd (i,j) hij).mono
    (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hhij)))
    (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hhij)))

/-- A finite family of fixed singular obstacles can be avoided simultaneously.
The fixed sets are NEVER shrunk or replaced in this construction. -/
theorem exists_finite_tubes_avoiding_fixed_closed
    {B X J L : Type*} [TopologicalSpace B] [TopologicalSpace X] [Fintype J] [Fintype L]
    (K : J → Set B) (hK : ∀ j, IsCompact (K j)) (ψ : J → B × ℂ → X)
    (hψ : ∀ j z, z ∈ K j → ContinuousAt (ψ j) (z, 0))
    (F : L → Set X) (hF : ∀ l, IsClosed (F l))
    (avoid : J → L → Prop)
    (hdis : ∀ j l, avoid j l → Disjoint ((fun z => ψ j (z, 0)) '' K j) (F l))
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ η : ℝ, 0 < η ∧ η < cap ∧ ∀ j l, avoid j l →
      Disjoint (ψ j '' (K j ×ˢ closedBall (0 : ℂ) η)) (F l) := by
  classical
  have hh (q : J × L) : ∃ r : ℝ, 0 < r ∧ (avoid q.1 q.2 →
      Disjoint (ψ q.1 '' (K q.1 ×ˢ closedBall (0 : ℂ) r)) (F q.2)) := by
    by_cases hq : avoid q.1 q.2
    · obtain ⟨r, hr, _, hrd⟩ := exists_closed_tube_avoiding_fixed_closed
        (K q.1) (hK q.1) (ψ q.1) (hψ q.1) (F q.2) (hF q.2)
        (hdis q.1 q.2 hq) cap hcap
      exact ⟨r, hr, fun _ => hrd⟩
    · exact ⟨cap, hcap, fun h => (hq h).elim⟩
  choose r hr hrd using hh
  obtain ⟨η, hη, hηr⟩ := exists_common_positive_width r hr
  refine ⟨min η (cap/2), lt_min hη (half_pos hcap),
    (min_le_right _ _).trans_lt (half_lt_self hcap), ?_⟩
  intro j l hjl
  apply (hrd (j,l) hjl).mono_left
  exact image_mono (Set.prod_mono Subset.rfl
    (closedBall_subset_closedBall ((min_le_left _ _).trans (hηr (j,l)).le)))

/-- Once empty pairs are separated, positive center intersections survive
because their witness points still lie in both ambient neighborhoods. -/
theorem ambient_intersection_nonempty_iff
    {X J : Type*} (U V : J → Set X) (hUV : ∀ j, U j ⊆ V j)
    (hempty : ∀ i j, ¬(U i ∩ U j).Nonempty → Disjoint (V i) (V j)) :
    ∀ i j, (V i ∩ V j).Nonempty ↔ (U i ∩ U j).Nonempty := by
  intro i j
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hxi, hxj⟩ := h
    exact Set.disjoint_left.mp (hempty i j hn) hxi hxj
  · rintro ⟨x, hxi, hxj⟩
    exact ⟨x, hUV i hxi, hUV j hxj⟩

end
end Ueda.Cover
