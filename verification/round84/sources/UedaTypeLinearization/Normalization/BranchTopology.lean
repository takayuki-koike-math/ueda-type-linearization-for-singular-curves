module
public import UedaTypeLinearization.Normalization.RegularOffCenter

/-! Embedded local branches and their open parts. These supply the overlap
topology used in the global normalization, without assuming a gluing theorem. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

theorem branchImage_closed (b : M.BranchImage) : IsClosed b.val := by
  rw [← M.distinctBranch_range b, ← image_univ]
  exact (M.distinctBranch b).proper_rootMap.isClosedMap _ isClosed_univ

def exclusiveBranch (b : M.BranchImage) : Set (RootSpace M.family) :=
  (⋃ c : {c : M.BranchImage // c ≠ b}, c.val.val)ᶜ

theorem exclusiveBranch_open (b : M.BranchImage) : IsOpen (M.exclusiveBranch b) :=
  (isClosed_iUnion_of_finite
    (fun c : {c : M.BranchImage // c ≠ b} => M.branchImage_closed c.val)).isOpen_compl

theorem exclusiveBranch_subset (b : M.BranchImage) : M.exclusiveBranch b ⊆ b.val := by
  intro e he
  obtain ⟨c, hc⟩ := M.distinctBranch_cover e
  by_cases hcb : c = b
  · simpa only [hcb] using hc
  · exact False.elim (he (mem_iUnion.mpr ⟨⟨c,hcb⟩,hc⟩))

theorem mem_exclusiveBranch (b : M.BranchImage) (e : RootSpace M.family) (hb : e ∈ b.val)
    (h : e ≠ M.origin ∨ Subsingleton M.BranchImage) : e ∈ M.exclusiveBranch b := by
  intro he
  obtain ⟨c, hc⟩ := mem_iUnion.mp he
  apply c.property
  rcases h with h0 | hs
  · exact M.distinctBranch_meet c.val b e h0 hc hb
  · exact hs.elim _ _

end PreparedModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

def curveInclusion : ↥(C ∩ S.domain) → C := Set.inclusion inter_subset_left

theorem curveInclusion_openEmbedding : IsOpenEmbedding S.curveInclusion := by
  apply IsOpenEmbedding.inclusion (show C ∩ S.domain ⊆ C from inter_subset_left)
  have h : (fun q : C => q.val) ⁻¹' (C ∩ S.domain) = (fun q : C => q.val) ⁻¹' S.domain := by
    ext q; simp only [mem_preimage, mem_inter_iff, q.property, true_and]
  rw [h]
  exact S.domain_open.preimage continuous_subtype_val

def curveDisc (b : S.model.BranchImage) (t : baseDisc 1) : C :=
  S.curveInclusion (S.fromRoot ((S.model.distinctBranch b).rootMap t))

theorem curveDisc_val (b : S.model.BranchImage) (t : baseDisc 1) :
    (S.curveDisc b t).val = S.branchDisc b t.val := rfl

theorem curveDisc_embedding (b : S.model.BranchImage) : IsEmbedding (S.curveDisc b) :=
  S.curveInclusion_openEmbedding.isEmbedding.comp
    (S.rootHomeomorph.isEmbedding.comp ((S.model.distinctBranch b).rootMap_closedEmbedding
      (S.model.distinctBranch_primitive b)).isEmbedding)

def openBranch (b : S.model.BranchImage) : Set C :=
  S.curveInclusion '' (S.rootHomeomorph '' S.model.exclusiveBranch b)

theorem openBranch_open (b : S.model.BranchImage) : IsOpen (S.openBranch b) :=
  S.curveInclusion_openEmbedding.isOpenMap _
    (S.rootHomeomorph.isOpenMap _ (S.model.exclusiveBranch_open b))

theorem openBranch_subset_range (b : S.model.BranchImage) : S.openBranch b ⊆ Set.range (S.curveDisc b) := by
  rintro q ⟨w, ⟨e, he, rfl⟩, rfl⟩
  have hb := S.model.exclusiveBranch_subset b he
  rw [← S.model.distinctBranch_range b] at hb
  obtain ⟨t, ht⟩ := hb
  exact ⟨t, congrArg (fun e => S.curveInclusion (S.fromRoot e)) ht⟩

theorem mem_openBranch (b : S.model.BranchImage) (t : baseDisc 1)
    (h : (S.curveDisc b t).val ≠ p ∨ (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrime) :
    S.curveDisc b t ∈ S.openBranch b := by
  let e := (S.model.distinctBranch b).rootMap t
  have he : e ∈ S.model.exclusiveBranch b := by
    apply S.model.mem_exclusiveBranch b e
    · rw [← S.model.distinctBranch_range b]; exact ⟨t,rfl⟩
    · rcases h with h0 | hp
      · left
        intro he
        apply h0
        have hz := congrArg (fun e => (S.fromRoot e).val) he
        exact hz.trans S.fromRoot_origin
      · exact Or.inr (S.unique_branch_of_prime hp)
  exact ⟨S.fromRoot e, ⟨e,he,rfl⟩,rfl⟩

end SurfaceModel
end
end Ueda.Normalization
