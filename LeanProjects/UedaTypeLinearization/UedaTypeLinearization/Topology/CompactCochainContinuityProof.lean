module
public import UedaTypeLinearization.Background.CompactCochainContinuity
public import Mathlib.Topology.Separation.Regular

/-! A direct finite-cochain proof of the former external premise BG-019.
The proof is topological: choose constant center gauges, take finite closed
supports, and remove the closed sets where an overlap equation fails. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [RegularSpace X]
    {C : Set X} {V : J → Set X}

/-- A center cochain is constant on the closed support of a small ambient
neighborhood. No extension theorem or cohomological premise is used. -/
theorem center_gauge_neighborhood (hV : ∀ j, IsOpen (V j))
    (a : Cochain (fun j => (Subtype.val : C → X) ⁻¹' V j))
    (j : J) (p : C) (hp : (p : X) ∈ V j) :
    ∃ W : Set X, IsOpen W ∧ (p : X) ∈ W ∧ closure W ⊆ V j ∧
      ∀ (q : C), (q : X) ∈ closure W → ∀ hq : (q : X) ∈ V j,
        a j ⟨q, hq⟩ = a j ⟨p, hp⟩ := by
  let F : Set ↥((Subtype.val : C → X) ⁻¹' V j) :=
    {q | a j q = a j ⟨p, hp⟩}
  have hF : IsOpen F := (a j).isLocallyConstant.isOpen_fiber _
  have ho : IsOpen ((Subtype.val : ↥((Subtype.val : C → X) ⁻¹' V j) → C) '' F) :=
    ((hV j).preimage continuous_subtypeVal).isOpenMap_subtypeVal F hF
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp ho
  have hpU : (p : X) ∈ U := by
    have hh : p ∈ (Subtype.val : ↥((Subtype.val : C → X) ⁻¹' V j) → C) '' F :=
      ⟨⟨p, hp⟩, rfl, rfl⟩
    change p ∈ (Subtype.val : C → X) ⁻¹' U
    rw [he]
    exact hh
  obtain ⟨A, hAn, hAc, hA⟩ :=
    exists_mem_nhds_isClosed_subset ((hU.inter (hV j)).mem_nhds ⟨hpU, hp⟩)
  have hs : closure (interior A) ⊆ U ∩ V j :=
    (closure_minimal interior_subset hAc).trans hA
  refine ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.mpr hAn,
    fun _ hx => (hs hx).2, ?_⟩
  intro q hq hqV
  have hh : q ∈ (Subtype.val : ↥((Subtype.val : C → X) ⁻¹' V j) → C) '' F :=
    he ▸ (show q ∈ (Subtype.val : C → X) ⁻¹' U from (hs hq).1)
  obtain ⟨r, hr, hrq⟩ := hh
  have heq : r = ⟨q, hqV⟩ := Subtype.ext hrq
  exact heq ▸ hr

/-- Finite ambient trivialization of a cocycle trivial on a compact set.
This theorem uses only regularity, compactness and locally constant maps. -/
theorem trivialNear_of_center_trivial (hC : IsCompact C)
    (hV : ∀ j, IsOpen (V j)) (hcover : C ⊆ ⋃ j, V j)
    (t : Cocycle V) (ht : classOf _ (t.onCenter V C) = 1) :
    ∃ (R : Type) (_ : Fintype R), Nonempty (TrivialNear C V t R) := by
  classical
  obtain ⟨a, ha⟩ := (classOf_eq_one_iff _ _).mp ht
  choose index hindex using (fun p : C => mem_iUnion.mp (hcover p.property))
  choose W hWo hpW hWsub hWa using
    (fun p : C => center_gauge_neighborhood hV a (index p) p (hindex p))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover W hWo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩)
  let R := ↥s
  let i : R → J := fun r => index r.val
  let w : R → Set X := fun r => W r.val
  let c : R → Circle := fun r => a (i r) ⟨r.val, hindex r.val⟩
  let good (r q : R) : Set X :=
    Subtype.val '' {x : ↥(V (i r) ∩ V (i q)) | t.val (i r) (i q) x = c r / c q}
  have hgood (r q : R) : IsOpen (good r q) :=
    ((hV (i r)).inter (hV (i q))).isOpenMap_subtypeVal _
      ((t.val (i r) (i q)).isLocallyConstant.isOpen_fiber _)
  have hcenter (r q : R) (x : X) (hx : x ∈ C)
      (hr : x ∈ closure (w r)) (hq : x ∈ closure (w q)) : x ∈ good r q := by
    have hxr : x ∈ V (i r) := hWsub r.val hr
    have hxq : x ∈ V (i q) := hWsub q.val hq
    have he := congrArg (fun b => b.val (i r) (i q) ⟨⟨x, hx⟩, hxr, hxq⟩) ha
    change a (i r) ⟨⟨x, hx⟩, hxr⟩ / a (i q) ⟨⟨x, hx⟩, hxq⟩ =
      t.val (i r) (i q) ⟨x, hxr, hxq⟩ at he
    rw [hWa r.val ⟨x, hx⟩ hr hxr, hWa q.val ⟨x, hx⟩ hq hxq] at he
    exact ⟨⟨x, hxr, hxq⟩, he.symm, rfl⟩
  let bad (r q : R) : Set X := (closure (w r) ∩ closure (w q)) \ good r q
  have hbad (r q : R) : IsClosed (bad r q) :=
    (isClosed_closure.inter isClosed_closure).inter (hgood r q).isClosed_compl
  let B : Set X := ⋃ r : R, ⋃ q : R, bad r q
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun r =>
    isClosed_iUnion_of_finite (hbad r))
  have hcB (x : X) (hx : x ∈ C) : x ∉ B := by
    intro hb
    obtain ⟨r, hr⟩ := mem_iUnion.mp hb
    obtain ⟨q, hbadx⟩ := mem_iUnion.mp hr
    exact hbadx.2 (hcenter r q x hx hbadx.1.1 hbadx.1.2)
  let domain (r : R) : Set X := w r \ B
  have hd (r : R) : domain r ⊆ V (i r) := fun x hx =>
    hWsub r.val (subset_closure hx.1)
  have hdc : C ⊆ ⋃ r, domain r := by
    intro x hx
    obtain ⟨p, hps, hp⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨p, hps⟩, hp, hcB x hx⟩
  have hlaw (r q : R) (x : X) (hr : x ∈ domain r) (hq : x ∈ domain q) :
      t.val (i r) (i q) ⟨x, hd r hr, hd q hq⟩ = c r / c q := by
    have hg : x ∈ good r q := by
      by_contra hn
      exact hr.2 (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨q,
        ⟨⟨subset_closure hr.1, subset_closure hq.1⟩, hn⟩⟩⟩)
    obtain ⟨z, hz, hzx⟩ := hg
    have he : z = ⟨x, hd r hr, hd q hq⟩ := Subtype.ext hzx
    exact he ▸ hz
  refine ⟨R, inferInstance, ⟨{
    domain := domain
    isOpen := fun r => IsOpen.inter (hWo r.val) hB.isOpen_compl
    source := i
    subordinate := hd
    covers := hdc
    gauge := fun r => LocallyConstant.const _ (c r)
    equation := ?_ }⟩⟩
  apply Subtype.ext
  funext r q
  apply LocallyConstant.ext
  intro x
  exact (hlaw r q x.val x.property.1 x.property.2).symm

end
end Ueda.Flat

namespace Ueda
open Set
open scoped Topology Manifold ContDiff

/-- BG-019 is now a theorem, rather than an external premise. -/
theorem compactUnitaryCochainContinuity (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] :
    Background.CompactUnitaryCochainContinuity X := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  intro C hC J V hV hc t ht
  exact Flat.trivialNear_of_center_trivial hC hV hc t ht

end Ueda
