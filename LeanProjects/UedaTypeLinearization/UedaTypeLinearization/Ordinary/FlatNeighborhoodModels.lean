module

public import UedaTypeLinearization.Formal.FlatFormalClasses

/-! Arbitrary ambient flat presentations, their ordinary restrictions and
their actual formal line classes. No quantitative model is chosen here. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X]

structure NeighborhoodPresentation (C : Set X) where
  Index : Type
  domain : Index → Set X
  isOpen : ∀ j, IsOpen (domain j)
  covers : C ⊆ ⋃ j, domain j
  transition : Cocycle domain

namespace NeighborhoodPresentation
variable {C : Set X} (A B : NeighborhoodPresentation C)

def common (j : A.Index × B.Index) : Set X := A.domain j.1 ∩ B.domain j.2
theorem common_open (j : A.Index × B.Index) : IsOpen (A.common B j) :=
  (A.isOpen j.1).inter (B.isOpen j.2)
theorem common_covers : C ⊆ ⋃ j, A.common B j := by
  intro p hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp (A.covers hp)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (B.covers hp)
  exact mem_iUnion.mpr ⟨(j, k), hj, hk⟩

def left : Refinement A.domain (A.common B) := ⟨id, continuous_id, Prod.fst, fun _ _ hp => hp.1⟩
def right : Refinement B.domain (A.common B) := ⟨id, continuous_id, Prod.snd, fun _ _ hp => hp.2⟩
def difference : Cocycle (A.common B) :=
  (A.left B).pull _ _ A.transition / (A.right B).pull _ _ B.transition

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

def centerClass (P : Ordinary.PicardTheory C) : Ordinary.PicardClass C :=
  P.flat A.Index A.domain A.isOpen A.covers (classOf _ (A.transition.onCenter A.domain C))

def formalClass : Formal.LineClass.{0} (E := ℂ × ℂ) C :=
  Formal.flatLineClass C A.domain A.isOpen A.covers (classOf _ (A.transition.onCenter A.domain C))

theorem common_center_class_eq (P : Ordinary.PicardTheory C)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (he : A.centerClass P = B.centerClass P) :
    classOf _ (((A.left B).pull _ _ A.transition).onCenter (A.common B) C) =
      classOf _ (((A.right B).pull _ _ B.transition).onCenter (A.common B) C) := by
  apply P.flat_injective hmax hC hcompact (A.common B) (A.common_open B) (A.common_covers B)
  exact (P.flat_refinement A.domain A.isOpen A.covers (A.common B) (A.common_open B)
    (A.common_covers B) Prod.fst (fun _ _ hp => hp.1) (A.transition.onCenter A.domain C)).trans
    (he.trans (P.flat_refinement B.domain B.isOpen B.covers (A.common B) (A.common_open B)
      (A.common_covers B) Prod.snd (fun _ _ hp => hp.2) (B.transition.onCenter B.domain C)).symm)

theorem difference_center_trivial (P : Ordinary.PicardTheory C)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (he : A.centerClass P = B.centerClass P) :
    classOf _ ((A.difference B).onCenter (A.common B) C) = 1 := by
  change classOf (fun j => (Subtype.val : C → X) ⁻¹' A.common B j)
    ((((A.left B).pull _ _ A.transition).onCenter (A.common B) C) /
      (((A.right B).pull _ _ B.transition).onCenter (A.common B) C)) = 1
  rw [map_div, A.common_center_class_eq B P hmax hC hcompact he]
  exact div_eq_one.mpr rfl

theorem formalClass_eq (P : Ordinary.PicardTheory C)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (he : A.centerClass P = B.centerClass P) :
    A.formalClass = B.formalClass := by
  have h := congrArg (Formal.flatLineClass C (A.common B) (A.common_open B) (A.common_covers B))
    (A.common_center_class_eq B P hmax hC hcompact he)
  exact (Formal.flatLineClass_refinement C A.domain A.isOpen A.covers (A.common B)
    (A.common_open B) (A.common_covers B) Prod.fst (fun _ _ hp => hp.1)
    (A.transition.onCenter A.domain C)).symm.trans
    (h.trans (Formal.flatLineClass_refinement C B.domain B.isOpen B.covers (A.common B)
      (A.common_open B) (A.common_covers B) Prod.snd (fun _ _ hp => hp.2)
      (B.transition.onCenter B.domain C)))

end NeighborhoodPresentation
end
end Ueda.Flat
