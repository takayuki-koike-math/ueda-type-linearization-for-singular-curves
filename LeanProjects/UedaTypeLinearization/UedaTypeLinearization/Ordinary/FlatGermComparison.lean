module

public import UedaTypeLinearization.Background.CompactCochainContinuity

/-! Holomorphically equal restrictions of arbitrary flat presentations give
an actual LC unitary change of frames on a finite common neighborhood cover. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] {C : Set X}

structure GermIso (A B : NeighborhoodPresentation C) where
  Index : Type
  [finite : Fintype Index]
  domain : Index → Set X
  isOpen : ∀ r, IsOpen (domain r)
  covers : C ⊆ ⋃ r, domain r
  left : Index → A.Index
  right : Index → B.Index
  sub_left : ∀ r, domain r ⊆ A.domain (left r)
  sub_right : ∀ r, domain r ⊆ B.domain (right r)
  gauge : Cochain domain
  equation : ∀ r s (p : ↥(domain r ∩ domain s)),
    A.transition.val (left r) (left s) ⟨p.val, sub_left r p.property.1, sub_left s p.property.2⟩ =
      (gauge r ⟨p.val, p.property.1⟩ / gauge s ⟨p.val, p.property.2⟩) *
        B.transition.val (right r) (right s) ⟨p.val, sub_right r p.property.1, sub_right s p.property.2⟩

namespace NeighborhoodPresentation
variable (A B : NeighborhoodPresentation C)

def germIsoOfDifference {R : Type} [Fintype R] (H : TrivialNear C (A.common B) (A.difference B) R) :
    GermIso A B where
  Index := R
  domain := H.domain
  isOpen := H.isOpen
  covers := H.covers
  left r := (H.source r).1
  right r := (H.source r).2
  sub_left r _ hp := (H.subordinate r hp).1
  sub_right r _ hp := (H.subordinate r hp).2
  gauge := H.gauge
  equation r s p := by
    have h := congrArg (fun t : Cocycle H.domain => t.val r s p) H.equation
    change H.gauge r ⟨p.val, p.property.1⟩ / H.gauge s ⟨p.val, p.property.2⟩ =
      A.transition.val (H.source r).1 (H.source s).1
        ⟨p.val, (H.subordinate r p.property.1).1, (H.subordinate s p.property.2).1⟩ /
        B.transition.val (H.source r).2 (H.source s).2
          ⟨p.val, (H.subordinate r p.property.1).2, (H.subordinate s p.property.2).2⟩ at h
    have h' := congrArg (fun z : Circle => z * B.transition.val (H.source r).2 (H.source s).2
      ⟨p.val, (H.subordinate r p.property.1).2, (H.subordinate s p.property.2).2⟩) h
    simpa only [div_mul_cancel] using h'.symm

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_germIso (hcontinuity : Background.CompactUnitaryCochainContinuity X)
    (P : Ordinary.PicardTheory C) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (he : A.centerClass P = B.centerClass P) : Nonempty (GermIso A B) := by
  obtain ⟨R, hR, ⟨H⟩⟩ := hcontinuity C hcompact _ (A.common B) (A.common_open B)
    (A.common_covers B) (A.difference B) (A.difference_center_trivial B P hmax hC hcompact he)
  letI := hR
  exact ⟨A.germIsoOfDifference B H⟩

end NeighborhoodPresentation

namespace GermIso
variable {A B : NeighborhoodPresentation C} (G : GermIso A B)

def neighborhood : Set X := ⋃ r, G.domain r
theorem neighborhood_open : IsOpen G.neighborhood := isOpen_iUnion G.isOpen
theorem contains_center : C ⊆ G.neighborhood := G.covers
theorem in_both_neighborhoods : G.neighborhood ⊆
    (⋃ j, A.domain j) ∩ (⋃ k, B.domain k) := by
  intro p hp
  obtain ⟨r, hr⟩ := mem_iUnion.mp hp
  exact ⟨mem_iUnion.mpr ⟨G.left r, G.sub_left r hr⟩,
    mem_iUnion.mpr ⟨G.right r, G.sub_right r hr⟩⟩

theorem gauge_unit (r : G.Index) (p : G.domain r) : ‖(G.gauge r p : ℂ)‖ = 1 := Circle.norm_coe _
theorem gauge_nonzero (r : G.Index) (p : G.domain r) : (G.gauge r p : ℂ) ≠ 0 := Circle.coe_ne_zero _
theorem gauge_locally_constant (r : G.Index) : IsLocallyConstant (G.gauge r) :=
  (G.gauge r).isLocallyConstant

end GermIso
end
end Ueda.Flat
