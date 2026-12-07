module
public import UedaTypeLinearization.OrdinaryGluing.UnitaryPresentations

/-! The original ordinary Picard theory, constructed from actual sheaves.
All eight original fields are supplied without a classical background premise. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

def HasUnitaryCocycle (L : Ordinary.PicardClass C) : Prop :=
  ∃ (J : Type) (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hc : C ⊆ ⋃ j, V j)
    (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)),
      flatLineClass C V hV hc (Flat.classOf _ t) = L

def unitarySubgroup : Subgroup (Ordinary.PicardClass C) where
  carrier := {L | HasUnitaryCocycle C L}
  one_mem' := by
    refine ⟨PUnit, fun _ => univ, fun _ => isOpen_univ,
      (fun _ _ => mem_iUnion.mpr ⟨PUnit.unit, trivial⟩), 1, ?_⟩
    rw [map_one, map_one]
  mul_mem' := by
    rintro x y ⟨J, V, hV, hc, t, rfl⟩ ⟨K, Z, hZ, hd, u, rfl⟩
    let W : J × K → Set X := fun p => V p.1 ∩ Z p.2
    have hW : ∀ p, IsOpen (W p) := fun p => (hV p.1).inter (hZ p.2)
    have hw : C ⊆ ⋃ p, W p := by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hx)
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hd hx)
      exact mem_iUnion.mpr ⟨(j, k), hj, hk⟩
    have hleft : ∀ p, W p ⊆ V p.1 := fun _ => inter_subset_left
    have hright : ∀ p, W p ⊆ Z p.2 := fun _ => inter_subset_right
    let a := (Ordinary.PicardTheory.centerRefinement V W Prod.fst hleft).pull _ _ t
    let b := (Ordinary.PicardTheory.centerRefinement Z W Prod.snd hright).pull _ _ u
    refine ⟨J × K, W, hW, hw, a * b, ?_⟩
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·)
      (flatLineClass_refinement C V hV hc W hW hw Prod.fst hleft t)
      (flatLineClass_refinement C Z hZ hd W hW hw Prod.snd hright u)
  inv_mem' := by
    rintro x ⟨J, V, hV, hc, t, rfl⟩
    refine ⟨J, V, hV, hc, t⁻¹, ?_⟩
    rw [map_inv, map_inv]

theorem mem_unitarySubgroup (L : Ordinary.PicardClass C) :
    L ∈ unitarySubgroup C ↔ Conormal.IsUnitaryFlatClass C (Ordinary.forgetClass C L) := by
  constructor
  · rintro ⟨J, V, hV, hc, t, ht⟩
    let T := unitaryPresentation C V hV hc t
    have hT : T.picardClass = L := (flat_represents C V hV T).symm.trans ht
    exact ⟨J, V, hV, _, ⟨T⟩, congrArg (Ordinary.forgetClass C) hT⟩
  · rintro ⟨J, V, hV, M, ⟨T⟩, he⟩
    exact ⟨J, V, hV, T.covers, T.transition,
      (flat_represents C V hV T).trans (Ordinary.forgetClass_injective C he)⟩

def ordinaryPicardTheory : Ordinary.PicardTheory C where
  group := lineClassCommGroup C
  unit := ordinary_unit_class C
  tensor := lineClass_mul_tensor C
  flat J V hV hc := flatLineClass C V hV hc
  flat_represents J V hV M T := flat_represents C V hV T
  flat_exists J V hV hc t := ⟨_, unitaryPresentation C V hV hc t, rfl⟩
  unitary := unitarySubgroup C
  mem_unitary := mem_unitarySubgroup C

end
end Ueda.OrdinaryGluing

namespace Ueda.Background
open scoped Topology Manifold ContDiff
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- C17 in its unchanged original form. The construction even works for
arbitrary subsets; reducedness is not needed for sheaf descent and Picard algebra. -/
theorem ordinaryLineBundleClassification : OrdinaryLineBundleClassification X :=
  fun C _ => ⟨OrdinaryGluing.ordinaryPicardTheory C⟩

end Ueda.Background
