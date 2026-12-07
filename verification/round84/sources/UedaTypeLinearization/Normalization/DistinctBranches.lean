module
public import UedaTypeLinearization.Normalization.BranchImages

/-! A finite family of distinct actual branch images, with one primitive disc
per image. Different discs meet only at the center. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def BranchImage := ↥(Set.range (fun j : M.BranchIndex => Set.range (M.primitiveBranch j).rootMap))

instance : Finite M.BranchImage := Set.finite_range _
instance : Fintype M.BranchImage := Fintype.ofFinite _

def distinctBranch (b : M.BranchImage) : M.LogRoot := M.primitiveBranch (Classical.choose b.property)

theorem distinctBranch_primitive (b : M.BranchImage) : (M.distinctBranch b).IsPrimitive :=
  (M.branch (Classical.choose b.property)).primitive_isPrimitive

theorem distinctBranch_range (b : M.BranchImage) : Set.range (M.distinctBranch b).rootMap = b.val :=
  Classical.choose_spec b.property

theorem distinctBranch_injective (b : M.BranchImage) : Function.Injective (M.distinctBranch b).rootMap :=
  (M.distinctBranch b).rootMap_injective (M.distinctBranch_primitive b)

theorem distinctBranch_meet (b c : M.BranchImage) (e : RootSpace M.family)
    (he : e ≠ M.origin) (hb : e ∈ b.val) (hc : e ∈ c.val) : b = c := by
  apply Subtype.ext
  rw [← M.distinctBranch_range b] at hb
  rw [← M.distinctBranch_range c] at hc
  rw [← M.distinctBranch_range b, ← M.distinctBranch_range c]
  exact (M.distinctBranch b).range_rootMap_eq_of_meet (M.distinctBranch c) e he hb hc

theorem distinctBranch_cover (e : RootSpace M.family) : ∃ b : M.BranchImage, e ∈ b.val := by
  obtain ⟨⟨j, t⟩, he⟩ := M.discMap_surjective e
  exact ⟨⟨Set.range (M.primitiveBranch j).rootMap, ⟨j, rfl⟩⟩, ⟨t, he⟩⟩

def SeparatedDiscSource := (b : M.BranchImage) × baseDisc 1

instance : TopologicalSpace M.SeparatedDiscSource :=
  inferInstanceAs (TopologicalSpace ((b : M.BranchImage) × baseDisc 1))
instance : T2Space M.SeparatedDiscSource :=
  inferInstanceAs (T2Space ((b : M.BranchImage) × baseDisc 1))

def separatedDiscMap (z : M.SeparatedDiscSource) : RootSpace M.family :=
  (M.distinctBranch z.1).rootMap z.2

theorem continuous_separatedDiscMap : Continuous M.separatedDiscMap := by
  apply continuous_sigma
  intro b
  exact (M.distinctBranch b).continuous_rootMap

theorem separatedDiscMap_surjective : Function.Surjective M.separatedDiscMap := by
  intro e
  obtain ⟨b, hb⟩ := M.distinctBranch_cover e
  rw [← M.distinctBranch_range b] at hb
  obtain ⟨t, ht⟩ := hb
  exact ⟨⟨b, t⟩, ht⟩

theorem closed_separatedDiscMap : IsClosedMap M.separatedDiscMap := by
  intro S hS
  have he : M.separatedDiscMap '' S = ⋃ b, (M.distinctBranch b).rootMap ''
      ((fun t : baseDisc 1 => (⟨b, t⟩ : M.SeparatedDiscSource)) ⁻¹' S) := by
    ext e
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨b, t⟩, ht, rfl⟩
      exact ⟨b, t, ht, rfl⟩
    · rintro ⟨b, t, ht, rfl⟩
      exact ⟨⟨b, t⟩, ht, rfl⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun b => (M.distinctBranch b).proper_rootMap.isClosedMap
    _ ((isClosed_sigma_iff.mp hS) b))

theorem finite_separatedDiscMap_fibre (e : RootSpace M.family) :
    (M.separatedDiscMap ⁻¹' {e}).Finite := by
  have he : M.separatedDiscMap ⁻¹' {e} = ⋃ b,
      Sigma.mk b '' ((M.distinctBranch b).rootMap ⁻¹' {e}) := by
    ext z
    rcases z with ⟨b, t⟩
    simp only [mem_iUnion, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · intro ht
      exact ⟨b, t, ht, rfl⟩
    · rintro ⟨c, u, hu, he⟩
      cases he
      exact hu
  rw [he]
  exact Set.finite_iUnion (fun b => ((M.distinctBranch b).finite_rootMap_fibre e).image _)

theorem proper_separatedDiscMap : IsProperMap M.separatedDiscMap :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨M.continuous_separatedDiscMap, M.closed_separatedDiscMap,
      fun e => (M.finite_separatedDiscMap_fibre e).isCompact⟩

theorem separatedDiscMap_injective_off_center (z w : M.SeparatedDiscSource)
    (he : M.separatedDiscMap z = M.separatedDiscMap w)
    (h0 : M.separatedDiscMap z ≠ M.origin) : z = w := by
  rcases z with ⟨b, t⟩
  rcases w with ⟨c, u⟩
  have hb : M.separatedDiscMap ⟨b, t⟩ ∈ b.val := by
    rw [← M.distinctBranch_range b]
    exact ⟨t, rfl⟩
  have hc : M.separatedDiscMap ⟨b, t⟩ ∈ c.val := by
    rw [he, ← M.distinctBranch_range c]
    exact ⟨u, rfl⟩
  have hbc := M.distinctBranch_meet b c _ h0 hb hc
  subst c
  have htu := M.distinctBranch_injective b he
  exact congrArg (Sigma.mk b) htu

end PreparedModel
end
end Ueda.Normalization
