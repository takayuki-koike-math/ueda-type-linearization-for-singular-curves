module
public import UedaTypeLinearization.Background.CompactCocycleExtension

/-! C16 follows from compact Hausdorff topology alone. Arbitrary covers
are reduced to finite subcovers, retaining the original transition functions.
An additional prescribed cover can also be refined, in particular the finite
ambient star cover constructed from a triangulation in Round76. -/
@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flat
variable {X J K : Type} [TopologicalSpace X] [T2Space X]

/-- Extend any unitary locally constant cocycle from a compact subset of
a Hausdorff space to an actual finite ambient refinement. -/
theorem neighborhoodCocycleExtension
    (C : Set X) (hC : IsCompact C) (U : J → Set X)
    (hU : ∀ j, IsOpen (U j)) (hc : C ⊆ ⋃ j, U j)
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j)) :
    ∃ (R : Type) (_ : Fintype R), Nonempty (NeighborhoodCocycleExtension C U t R) := by
  classical
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U hU hc
  let R := ↥s
  let V : R → Set X := fun r => U r.val
  have hvc : C ⊆ ⋃ r, V r := by
    intro x hx
    obtain ⟨j,hjs,hj⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨j,hjs⟩,hj⟩
  let P : Refinement (fun j => (Subtype.val : C → X) ⁻¹' U j)
      (fun r => (Subtype.val : C → X) ⁻¹' V r) :=
    ⟨id,continuous_id,Subtype.val,fun _ _ hx => hx⟩
  let t' := P.pull _ _ t
  obtain ⟨H,_⟩ := finite_neighborhoodCocycleExtension C hC V (fun r => hU r.val) hvc t'
  refine ⟨R,inferInstance,⟨{
    domain := H.domain
    isOpen := H.isOpen
    source := fun r => (H.source r).val
    subordinate := H.subordinate
    covers := H.covers
    transition := H.transition
    agrees := ?_ }⟩⟩
  intro r q x hr hq
  refine (H.agrees r q x hr hq).trans ?_
  rw [t'.toComplex_on _ _ _ x (H.subordinate r hr) (H.subordinate q hq),
    t.toComplex_on _ _ _ x (H.subordinate r hr) (H.subordinate q hq)]
  rfl

/-- The extension can simultaneously refine any further prescribed open
cover. This applies to the finite ambient star cover without changing the
given cocycle or adding a triangulation/retraction hypothesis. -/
theorem neighborhoodCocycleExtension_refining
    (C : Set X) (hC : IsCompact C) (U : J → Set X)
    (hU : ∀ j, IsOpen (U j)) (hcU : C ⊆ ⋃ j, U j)
    (W : K → Set X) (hW : ∀ k, IsOpen (W k)) (hcW : C ⊆ ⋃ k, W k)
    (t : Cocycle (fun j => (Subtype.val : C → X) ⁻¹' U j)) :
    ∃ (R : Type) (_ : Fintype R) (H : NeighborhoodCocycleExtension C U t R)
      (f : R → K), ∀ r, H.domain r ⊆ W (f r) := by
  let V : J × K → Set X := fun p => U p.1 ∩ W p.2
  have hv (p : J × K) : IsOpen (V p) := (hU p.1).inter (hW p.2)
  have hvc : C ⊆ ⋃ p, V p := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcU hx)
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hcW hx)
    exact mem_iUnion.mpr ⟨(j,k),hj,hk⟩
  let P : Refinement (fun j => (Subtype.val : C → X) ⁻¹' U j)
      (fun p => (Subtype.val : C → X) ⁻¹' V p) :=
    ⟨id,continuous_id,Prod.fst,fun _ _ hx => hx.1⟩
  let t' := P.pull _ _ t
  obtain ⟨R,hR,⟨H⟩⟩ := neighborhoodCocycleExtension C hC V hv hvc t'
  let D : NeighborhoodCocycleExtension C U t R := {
    domain := H.domain
    isOpen := H.isOpen
    source := fun r => (H.source r).1
    subordinate := fun r x hx => (H.subordinate r hx).1
    covers := H.covers
    transition := H.transition
    agrees := by
      intro r q x hr hq
      refine (H.agrees r q x hr hq).trans ?_
      rw [t'.toComplex_on _ _ _ x (H.subordinate r hr) (H.subordinate q hq),
        t.toComplex_on _ _ _ x (H.subordinate r hr).1 (H.subordinate q hq).1]
      rfl }
  exact ⟨R,hR,D,fun r => (H.source r).2,fun r x hx => (H.subordinate r hx).2⟩

end Flat

/-- Original C16, with unchanged quantifiers and fields, is a theorem.
The proof needs no named background input, not even triangulation. -/
theorem Background.surfaceFlatNeighborhoodExtension (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] :
    Background.SurfaceFlatNeighborhoodExtension X := by
  intro C _ hC J U hU hc t
  exact Flat.neighborhoodCocycleExtension C hC U hU hc t

end
end Ueda
