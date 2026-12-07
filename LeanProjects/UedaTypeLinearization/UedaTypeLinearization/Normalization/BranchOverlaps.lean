module
public import UedaTypeLinearization.Normalization.GlobalBranchSet

/-! The local branch maps have open overlaps, with the subspace topology
coming from the actual embedded discs. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

theorem points_equal_in_overlap (a b : BranchSource C hC)
    (hne : point hC a ≠ point hC b) (t u : baseDisc 1)
    (hp : point hC (localDisc hC a t) = point hC (localDisc hC b u)) :
    localDisc hC a t = localDisc hC b u := by
  apply eq_of_point_eq_of_prime hC _ _ hp
  by_cases hr : (point hC (localDisc hC a t)).val ≠ (point hC a).val
  · exact (curveModel C hC a.1).prime_off_center hC _ (localDisc_base_mem hC a t) hr
  · have hr' : (point hC (localDisc hC b u)).val ≠ (point hC b).val := by
      intro hb
      apply hne
      apply Subtype.ext
      exact (not_ne_iff.mp hr).symm.trans ((congrArg Subtype.val hp).trans hb)
    rw [hp]
    exact (curveModel C hC b.1).prime_off_center hC _ (localDisc_base_mem hC b u) hr'

theorem mem_range_localDisc_iff_openBranch (a b : BranchSource C hC)
    (hne : point hC a ≠ point hC b) (t : baseDisc 1) :
    localDisc hC b t ∈ Set.range (localDisc hC a) ↔
      (curveModel C hC b.1).curveDisc b.2 t ∈ (curveModel C hC a.1).openBranch a.2 := by
  constructor
  · rintro ⟨u,hu⟩
    have hp := congrArg (point hC) hu
    rw [point_localDisc,point_localDisc] at hp
    rw [← hp]
    apply (curveModel C hC a.1).mem_openBranch a.2 u
    by_cases hz : ((curveModel C hC a.1).curveDisc a.2 u).val = a.1.val
    · right
      have hmem := localDisc_base_mem hC b t
      rw [point_localDisc, ← hp] at hmem
      rw [hz] at hmem
      exact (curveModel C hC b.1).prime_off_center hC _ hmem
        (fun h => hne (Subtype.ext h))
    · exact Or.inl hz
  · intro ht
    obtain ⟨u,hu⟩ := (curveModel C hC a.1).openBranch_subset_range a.2 ht
    refine ⟨u,points_equal_in_overlap hC a b hne u t ?_⟩
    rw [point_localDisc,point_localDisc]
    exact hu

theorem localDisc_overlap_open (a b : BranchSource C hC)
    (V : Set (baseDisc 1)) (hV : IsOpen V) :
    IsOpen (localDisc hC b ⁻¹' (localDisc hC a '' V)) := by
  classical
  by_cases hab : a = b
  · subst b
    rwa [Set.preimage_image_eq V (localDisc_injective hC a)]
  by_cases hp : point hC a = point hC b
  · have he : localDisc hC b ⁻¹' (localDisc hC a '' V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨u,hu,he⟩
      exact hab (localDisc_same_center hC a b hp u t he)
    rw [he]
    exact isOpen_empty
  · obtain ⟨W,hW,hWV⟩ := ((curveModel C hC a.1).curveDisc_embedding a.2).isInducing.isOpen_iff.mp hV
    have he : localDisc hC b ⁻¹' (localDisc hC a '' V) =
        (curveModel C hC b.1).curveDisc b.2 ⁻¹' ((curveModel C hC a.1).openBranch a.2 ∩ W) := by
      ext t
      constructor
      · rintro ⟨u,hu,hut⟩
        refine ⟨(mem_range_localDisc_iff_openBranch hC a b hp t).mp ⟨u,hut⟩, ?_⟩
        have hpt := congrArg (point hC) hut
        rw [point_localDisc,point_localDisc] at hpt
        rw [← hpt]
        exact (show u ∈ (curveModel C hC a.1).curveDisc a.2 ⁻¹' W from hWV.symm ▸ hu)
      · rintro ⟨ht,hWt⟩
        obtain ⟨u,hu⟩ := (mem_range_localDisc_iff_openBranch hC a b hp t).mpr ht
        refine ⟨u, ?_,hu⟩
        rw [← hWV]
        have hpt := congrArg (point hC) hu
        rw [point_localDisc,point_localDisc] at hpt
        change (curveModel C hC a.1).curveDisc a.2 u ∈ W
        rw [hpt]
        exact hWt
    rw [he]
    exact (((curveModel C hC a.1).openBranch_open a.2).inter hW).preimage
      ((curveModel C hC b.1).curveDisc_embedding b.2).continuous

end BranchSource
end
end Ueda.Normalization
