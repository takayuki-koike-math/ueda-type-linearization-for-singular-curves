module

public import UedaTypeLinearization.CoverConstruction.FiniteSeparatedNeighborhoods
public import UedaTypeLinearization.CoverConstruction.FrameFirstOrder

/-!
# A finite auxiliary refinement retaining the prescribed functions

The finite distinguished set is an input. Starting with an actual open
cover, disjoint neighbourhoods of its distinguished points and a finite
subcover of the compact remainder are constructed. Each distinguished
point belongs to exactly one final patch. All functions and transitions
are restricted from their original labels.
-/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Cover
noncomputable section

variable {X J Λ K : Type} [TopologicalSpace X]

/-- The output of finite selection, including the original auxiliary label. -/
structure SingularPreservingRefinement (C : Set X) (p : J → X) (U : Λ → Set X) (K : Type) where
  domain : K → Set X
  source : K → Λ
  isOpen : ∀ k, IsOpen (domain k)
  subordinate : ∀ k, domain k ⊆ U (source k)
  covers : C ⊆ ⋃ k, domain k
  singularIndex : J → K
  singularIndex_injective : Function.Injective singularIndex
  singular_disjoint : Pairwise (fun i j => Disjoint (domain (singularIndex i)) (domain (singularIndex j)))
  singular_mem_iff : ∀ j k, p j ∈ domain k ↔ k = singularIndex j

/-- Neither finiteness of the auxiliary cover nor an already separated
choice is assumed. The finite index type is J plus a finite set of old labels. -/
theorem exists_finite_singularPreservingRefinement [T2Space X] [Fintype J]
    (C : Set X) (hC : IsCompact C) (p : J → X) (hp : Function.Injective p)
    (hpC : ∀ j, p j ∈ C) (U : Λ → Set X) (hU : ∀ a, IsOpen (U a))
    (hcover : C ⊆ ⋃ a, U a) :
    ∃ t : Finset Λ, Nonempty (SingularPreservingRefinement C p U (J ⊕ ↥t)) := by
  classical
  have hlabels : ∀ j, ∃ a, p j ∈ U a := fun j => mem_iUnion.mp (hcover (hpC j))
  choose κ hκ using hlabels
  obtain ⟨S, hS, hdis⟩ := exists_disjoint_open_subneighborhoods p hp
    (fun j => U (κ j)) (fun j => hU (κ j)) hκ
  let R := fun a => U a \ Set.range p
  have hR : ∀ a, IsOpen (R a) := fun a =>
    (hU a).inter (Set.finite_range p).isClosed.isOpen_compl
  have hK : IsCompact (C \ ⋃ j, S j) :=
    isCompact_outside_inner hC S (fun j => (hS j).1)
  have hRC : C \ ⋃ j, S j ⊆ ⋃ a, R a := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx.1)
    refine mem_iUnion.mpr ⟨a, ha, ?_⟩
    rintro ⟨j, rfl⟩
    exact hx.2 (mem_iUnion.mpr ⟨j, (hS j).2.1⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover R hR hRC
  let W : J ⊕ ↥t → Set X := Sum.elim S (fun a => R a.val)
  let ρ : J ⊕ ↥t → Λ := Sum.elim κ (fun a => a.val)
  refine ⟨t, ⟨{
    domain := W
    source := ρ
    isOpen := ?_
    subordinate := ?_
    covers := ?_
    singularIndex := Sum.inl
    singularIndex_injective := Sum.inl_injective
    singular_disjoint := hdis
    singular_mem_iff := ?_
  }⟩⟩
  · intro k
    cases k with
    | inl j => exact (hS j).1
    | inr a => exact hR a.val
  · intro k
    cases k with
    | inl j => exact (hS j).2.2
    | inr a => exact sdiff_subset
  · intro x hx
    by_cases hs : x ∈ ⋃ j, S j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hs
      exact mem_iUnion.mpr ⟨Sum.inl j, hj⟩
    · obtain ⟨a, hat, ha⟩ := mem_iUnion₂.mp (ht ⟨hx, hs⟩)
      exact mem_iUnion.mpr ⟨Sum.inr ⟨a, hat⟩, ha⟩
  · intro j k
    cases k with
    | inl l =>
      change p j ∈ S l ↔ Sum.inl l = (Sum.inl j : J ⊕ ↥t)
      constructor
      · intro hj
        have hl : l = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hdis hne) hj (hS j).2.1
        rw [hl]
      · intro h
        have hl : l = j := Sum.inl.inj h
        subst l
        exact (hS j).2.1
    | inr a =>
      constructor
      · intro hj
        exact (hj.2 (mem_range_self j)).elim
      · intro h
        cases h

namespace SingularPreservingRefinement

variable {C : Set X} {p : J → X} {U : Λ → Set X}
  (A : SingularPreservingRefinement C p U K)

/-- Each selected patch contains at most one distinguished point. -/
theorem at_most_one_singular (i j : J) (k : K)
    (hi : p i ∈ A.domain k) (hj : p j ∈ A.domain k) : i = j := by
  apply A.singularIndex_injective
  exact ((A.singular_mem_iff i k).mp hi).symm.trans ((A.singular_mem_iff j k).mp hj)

/-- Restrictions retain the original point-dependent transition functions. -/
theorem transition_locally_constant {M : Type} (T : Λ → Λ → X → M)
    (hlc : ∀ a b, IsLocallyConstant (fun x : ↥(U a ∩ U b) => T a b x)) (i j : K) :
    IsLocallyConstant (fun x : ↥(A.domain i ∩ A.domain j) => T (A.source i) (A.source j) x) :=
  (hlc (A.source i) (A.source j)).comp_continuous
    (continuous_subtypeVal.subtype_mk
      (fun x => ⟨A.subordinate i x.property.1, A.subordinate j x.property.2⟩))

/-- A pointwise torsion order remains the same on all refined overlaps. -/
theorem transition_root_property (T : Λ → Λ → X → ℂ) (m : ℕ)
    (hroot : ∀ a b x, x ∈ U a ∩ U b → T a b x ^ m = 1)
    (i j : K) (x : X) (hx : x ∈ A.domain i ∩ A.domain j) :
    T (A.source i) (A.source j) x ^ m = 1 :=
  hroot (A.source i) (A.source j) x ⟨A.subordinate i hx.1, A.subordinate j hx.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- The same tuple and same transition system restrict to this actual finite cover. -/
theorem preserves_type
    (hU : ∀ a, IsOpen (U a))
    (T : ∀ a b, StalkOverlapPoints C U a b → Matrix (Fin 1) (Fin 1) ℂ)
    (σ : Λ → X → EuclideanSpace ℂ (Fin 1))
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (σ a) (U a))
    (m : ℕ) (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) C U hU T) m
      (sectionPolynomialSystem C U hU T σ hσ)) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) C A.domain A.isOpen
      (refinedSectionStalkTransition C U A.domain A.source A.subordinate T)) m
      (sectionPolynomialSystem C A.domain A.isOpen
        (refinedSectionStalkTransition C U A.domain A.source A.subordinate T)
        (fun k => σ (A.source k)) (fun k => (hσ (A.source k)).mono (A.subordinate k))) :=
  prescribed_type_on_refinement C U A.domain hU A.isOpen A.source A.subordinate T σ hσ m ht

/-- Actual ideal generation survives the selected finite refinement as well. -/
theorem preserves_generation
    (hU : ∀ a, IsOpen (U a))
    (σ : Λ → X → EuclideanSpace ℂ (Fin 1))
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (σ a) (U a))
    (hgen : ∀ a q (hq : q ∈ C ∩ U a),
      Ideal.span (Set.range (manifoldPointCoordinates (U a) (hU a) (σ a) (hσ a) q hq.2)) =
        centerStalkIdeal 𝓘(ℂ, E) C q) :
    ∀ k q (hq : q ∈ C ∩ A.domain k),
      Ideal.span (Set.range (manifoldPointCoordinates (A.domain k) (A.isOpen k) (σ (A.source k))
        ((hσ (A.source k)).mono (A.subordinate k)) q hq.2)) = centerStalkIdeal 𝓘(ℂ, E) C q :=
  prescribed_generation_on_refinement C U A.domain hU A.isOpen A.source A.subordinate σ hσ hgen

end SingularPreservingRefinement
end
end Ueda.Cover
