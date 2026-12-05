module

public import UedaTypeLinearization.Main.FiniteType

/-!
# Retaining finite-order transition values after ambient shrinking

Source status: NOT compiled in this session.

Agreement with a root-of-unity transition on the center does not by itself
justify the same assertion at every ambient overlap point. We use local
constancy and the inherited finite compact-cover shrinking theorem to
establish it on an actual smaller cover.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Topology

variable {X J M : Type} [TopologicalSpace X] [T2Space X] [Fintype J]

/-- Enforce any pointwise property of locally constant overlap data on a
smaller finite cover when it holds on all center overlaps. -/
public theorem shrink_locally_constant_transition_property
    (Z : Set X) (hZ : IsCompact Z)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : Z ⊆ ⋃ j, V j)
    (T : J → J → X → M)
    (hloc : ∀ j k, IsLocallyConstant (fun x : ↥(V j ∩ V k) => T j k x))
    (Q : J → J → M → Prop)
    (hcenter : ∀ j k x, x ∈ Z ∩ (V j ∩ V k) → Q j k (T j k x)) :
    ∃ W : J → Set X, (∀ j, IsOpen (W j)) ∧ (∀ j, W j ⊆ V j) ∧
      Z ⊆ ⋃ j, W j ∧ ∀ j k x, x ∈ W j ∩ W k → Q j k (T j k x) := by
  apply finite_open_gluing_of_eventual_equalities Z hZ V hV hcover
    (fun j k x => Q j k (T j k x))
  intro j k
  rw [eventually_nhdsSet_iff_forall]
  intro p hp
  have h := locallyConstant_on_open_eventually_eq (V j ∩ V k)
    ((hV j).inter (hV k)) (T j k) (hloc j k) p hp.2
  filter_upwards [h] with x hx
  rw [hx]
  exact hcenter j k p hp

end Topology

variable {E X J ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι]

/-- Restrict a realized system without losing its actual ideal generation
or its prescribed first-order comparison. -/
@[expose] public def LinearizedSystem.restrict
    {P : PreparedCover E X J ι} (L : LinearizedSystem P)
    (W : J → Set X) (hW : ∀ j, IsOpen (W j))
    (hWL : ∀ j, W j ⊆ L.domain j) (hcover : P.Z ⊆ ⋃ j, W j) :
    LinearizedSystem P where
  domain := W
  coord := L.coord
  transition := L.transition
  isOpen := hW
  subordinate := fun j => (hWL j).trans (L.subordinate j)
  holomorphic := fun j => (L.holomorphic j).mono (hWL j)
  covers := hcover
  zero_iff := fun j x hx => L.zero_iff j x (hWL j hx)
  frame := by
    intro j p hp
    exact L.frame j p ⟨hp.1, hWL j hp.2⟩
  locally_constant := by
    intro j k
    exact (L.locally_constant j k).comp_continuous
      (continuous_subtypeVal.subtype_mk
        (fun x => ⟨hWL j x.property.1, hWL k x.property.2⟩))
  unitary := fun j k x hx => L.unitary j k x ⟨hWL j hx.1, hWL k hx.2⟩
  matches_center := fun j k p hp =>
    L.matches_center j k p ⟨hWL j hp.1, hWL k hp.2⟩
  equation := fun j k x hx => L.equation j k x ⟨hWL j hx.1, hWL k hx.2⟩
  diagonal := fun j x hx => L.diagonal j x (hWL j hx)
  cocycle := fun j k l x hx =>
    L.cocycle j k l x ⟨⟨hWL j hx.1.1, hWL k hx.1.2⟩, hWL l hx.2⟩

/-- Preserve a property of the originally prescribed center transitions.
This theorem constructs the further shrinking; it does not assume that
the old ambient extension already has the property away from the center. -/
public theorem LinearizedSystem.ensure_transition_property
    {P : PreparedCover E X J ι} (L : LinearizedSystem P)
    (Q : J → J → Matrix ι ι ℂ → Prop)
    (hQ : ∀ j k (p : StalkOverlapPoints P.Z P.V j k), Q j k (P.T j k p)) :
    ∃ L' : LinearizedSystem P,
      ∀ j k x, x ∈ L'.domain j ∩ L'.domain k → Q j k (L'.transition j k x) := by
  have hcenter : ∀ j k x, x ∈ P.Z ∩ (L.domain j ∩ L.domain k) →
      Q j k (L.transition j k x) := by
    intro j k x hx
    let p : StalkOverlapPoints P.Z P.V j k :=
      ⟨x, hx.1, L.subordinate j hx.2.1, L.subordinate k hx.2.2⟩
    have he := L.matches_center j k p hx.2
    rw [he]
    exact hQ j k p
  obtain ⟨W, hW, hWL, hcover, hproperty⟩ :=
    shrink_locally_constant_transition_property P.Z P.hZ L.domain L.isOpen L.covers
      L.transition L.locally_constant Q hcenter
  exact ⟨L.restrict W hW hWL hcover, hproperty⟩

end

end Ueda.Main
