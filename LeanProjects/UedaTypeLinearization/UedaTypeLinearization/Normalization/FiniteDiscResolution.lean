module
public import UedaTypeLinearization.Normalization.ProperParametrization
public import Mathlib.Topology.Connected.LocallyPathConnected

/-! A finite disjoint union of discs maps properly and surjectively onto the
prepared curve. Each disc is embedded, but identical branch images have not
yet been quotiented. Hence this is not claimed to be the global normalization. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PreparedModel
variable {s : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} (M : PreparedModel s Ω)

def DiscSource := (j : M.BranchIndex) × baseDisc 1

instance : TopologicalSpace M.DiscSource := inferInstanceAs (TopologicalSpace ((j : M.BranchIndex) × baseDisc 1))

def discMap (z : M.DiscSource) : RootSpace M.family := (M.primitiveBranch z.1).rootMap z.2

theorem continuous_discMap : Continuous M.discMap := by
  apply continuous_sigma
  intro j
  exact (M.primitiveBranch j).continuous_rootMap

theorem discMap_surjective : Function.Surjective M.discMap := by
  intro e
  obtain ⟨j, t, ht, he⟩ := M.finite_primitive_discs_cover e
  refine ⟨⟨j, ⟨t, ht⟩⟩, ?_⟩
  have hpnt := M.preparation.coordinateChange.injective he
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg (fun q : ℂ × ℂ => q.1) hpnt))
    (congrArg (fun q : ℂ × ℂ => q.2) hpnt)

theorem closed_discMap : IsClosedMap M.discMap := by
  intro S hS
  have he : M.discMap '' S = ⋃ j, (M.primitiveBranch j).rootMap ''
      ((fun t : baseDisc 1 => (⟨j, t⟩ : M.DiscSource)) ⁻¹' S) := by
    ext e
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨⟨j, t⟩, ht, rfl⟩
      exact ⟨j, t, ht, rfl⟩
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨⟨j, t⟩, ht, rfl⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun j => (M.primitiveBranch j).proper_rootMap.isClosedMap
    _ ((isClosed_sigma_iff.mp hS) j))

theorem finite_discMap_fibre (e : RootSpace M.family) : (M.discMap ⁻¹' {e}).Finite := by
  have he : M.discMap ⁻¹' {e} = ⋃ j,
      Sigma.mk j '' ((M.primitiveBranch j).rootMap ⁻¹' {e}) := by
    ext z
    rcases z with ⟨j, t⟩
    simp only [mem_iUnion, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · intro ht
      exact ⟨j, t, ht, rfl⟩
    · rintro ⟨k, u, hu, he⟩
      cases he
      exact hu
  rw [he]
  exact Set.finite_iUnion (fun j => ((M.primitiveBranch j).finite_rootMap_fibre e).image _)

theorem proper_discMap : IsProperMap M.discMap :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨M.continuous_discMap, M.closed_discMap, fun e => (M.finite_discMap_fibre e).isCompact⟩

theorem quotient_discMap : IsQuotientMap M.discMap :=
  M.closed_discMap.isQuotientMap M.continuous_discMap M.discMap_surjective

theorem locallyPathConnected_rootSpace : LocallyPathConnectedSpace (RootSpace M.family) := by
  letI : LocallyPathConnectedSpace (baseDisc 1) := (baseDisc 1).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace M.DiscSource := inferInstanceAs
    (LocallyPathConnectedSpace ((j : M.BranchIndex) × baseDisc 1))
  exact M.quotient_discMap.locallyPathConnectedSpace

end PreparedModel
end
end Ueda.Normalization
