module

public import UedaTypeLinearization.OrdinaryGluing.GlobalCechClassification


/-! Product representatives and their covering-independent classes. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000
set_option Elab.async false
variable {X : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X)

def globalOfClass {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) :
    Class C W → GlobalClass C :=
  Quotient.lift (fun a => Quotient.mk _ (⟨R, W, hc, a⟩ : Presentation C)) (by
    intro a b h
    apply Quotient.sound
    exact (Presentation.compatible_iff_iso _ _).mpr
      ((class_eq_iff_sheafIso C W a b).mp (Quotient.sound h)))

namespace Presentation
variable {C} (A B : Presentation C)

def product : Presentation C where
  Index := A.Index × B.Index
  opens := A.commonOpen B
  covers := A.commonCover B
  cocycle := (A.leftRefinement B).pullCocycle A.cocycle * (A.rightRefinement B).pullCocycle B.cocycle

def inverse : Presentation C where
  Index := A.Index
  opens := A.opens
  covers := A.covers
  cocycle := A.cocycle⁻¹

def identity (C : Set X) : Presentation C where
  Index := Unit
  opens _ := ⊤
  covers _ := ⟨(), trivial⟩
  cocycle := 1

def toGlobal : GlobalClass C := Quotient.mk _ A

theorem toGlobal_eq_iff : A.toGlobal = B.toGlobal ↔ A.Compatible B := Quotient.eq

variable {R : Type} {W : R → Opens C} (hc : ∀ p : C, ∃ r, p ∈ W r)
  (F : Descent.Refinement C A.opens W) (G : Descent.Refinement C B.opens W)

theorem globalOfClass_refine :
    globalOfClass C W hc (classOf C W (F.pullCocycle A.cocycle)) = A.toGlobal := by
  apply Quotient.sound
  exact (Presentation.compatible_iff_iso _ A).mpr ⟨(F.sheafIso A.cocycle.val A.cocycle.property).symm⟩

def productRefinement : Descent.Refinement C (A.product B).opens W where
  source r := (F.source r, G.source r)
  subordinate r _ hp := ⟨F.subordinate r hp, G.subordinate r hp⟩
  covers := hc

theorem productRefinement_pull :
    (A.productRefinement B hc F G).pullCocycle (A.product B).cocycle =
      F.pullCocycle A.cocycle * G.pullCocycle B.cocycle := by
  apply Subtype.ext
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext p
  rfl

theorem product_global : (A.product B).toGlobal =
    globalOfClass C W hc (classOf C W (F.pullCocycle A.cocycle) * classOf C W (G.pullCocycle B.cocycle)) := by
  rw [← map_mul, ← A.productRefinement_pull B hc F G]
  exact (Presentation.globalOfClass_refine _ hc (A.productRefinement B hc F G)).symm

theorem refined_class_eq (h : A.Compatible B) :
    classOf C W (F.pullCocycle A.cocycle) = classOf C W (G.pullCocycle B.cocycle) := by
  obtain ⟨e⟩ := (A.compatible_iff_iso B).mp h
  exact (class_eq_iff_sheafIso C W _ _).mpr
   ⟨(F.sheafIso A.cocycle.val A.cocycle.property).symm ≪≫ e ≪≫ G.sheafIso B.cocycle.val B.cocycle.property⟩

end Presentation

namespace Refinement
variable {R S T : Type} {W : R → Opens C} {V : S → Opens C} {Z : T → Opens C}

def comp (F : Descent.Refinement C W V) (G : Descent.Refinement C V Z) :
    Descent.Refinement C W Z where
  source := F.source ∘ G.source
  subordinate r := (G.subordinate r).trans (F.subordinate (G.source r))
  covers := G.covers

def refl (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) : Descent.Refinement C W W where
  source := id
  subordinate _ := le_rfl
  covers := hc

theorem refl_pull (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) (a : Cocycle C W) :
    (refl C W hc).pullCocycle a = a := by
  apply Subtype.ext
  funext r s
  apply Units.ext
  apply Subtype.ext
  funext p
  rfl

end Refinement

namespace Presentation
variable {C} {A A' B B' : Presentation C}

theorem product_congr (hA : A.Compatible A') (hB : B.Compatible B') :
    (A.product B).toGlobal = (A'.product B').toGlobal := by
  let L := A.product B
  let R := A'.product B'
  let W := L.commonOpen R
  let hc := L.commonCover R
  let F := Refinement.comp C (A.leftRefinement B) (L.leftRefinement R)
  let G := Refinement.comp C (A.rightRefinement B) (L.leftRefinement R)
  let F' := Refinement.comp C (A'.leftRefinement B') (L.rightRefinement R)
  let G' := Refinement.comp C (A'.rightRefinement B') (L.rightRefinement R)
  exact (A.product_global B hc F G).trans
    ((congrArg (globalOfClass C W hc)
      (congrArg₂ (· * ·) (A.refined_class_eq A' F F' hA) (B.refined_class_eq B' G G' hB))).trans
        (A'.product_global B' hc F' G').symm)

end Presentation
end
end Ueda.OrdinaryGluing.Cech
