module

public import UedaTypeLinearization.OrdinaryGluing.GlobalGroupCovers
public import Mathlib.Algebra.Group.TransferInstance


/-! The all-cover ordinary Cech classes form a commutative group. -/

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

namespace Presentation
variable {C}

theorem inverse_congr {A B : Presentation C} (h : A.Compatible B) :
    A.inverse.toGlobal = B.inverse.toGlobal := by
  let W := A.commonOpen B
  let hc := A.commonCover B
  let F := A.leftRefinement B
  let G := A.rightRefinement B
  have hi : classOf C W (F.pullCocycle A.inverse.cocycle) =
      classOf C W (G.pullCocycle B.inverse.cocycle) := by
    simpa only [inverse, map_inv] using congrArg Inv.inv (A.refined_class_eq B F G h)
  exact (A.inverse.globalOfClass_refine hc F).symm.trans
    ((congrArg (globalOfClass C W hc) hi).trans (B.inverse.globalOfClass_refine hc G))

theorem product_comm (A B : Presentation C) :
    (A.product B).toGlobal = (B.product A).toGlobal := by
  let hc := A.commonCover B
  let F := A.leftRefinement B
  let G := A.rightRefinement B
  exact (A.product_global B hc F G).trans
    ((congrArg (globalOfClass C (A.commonOpen B) hc) (mul_comm _ _)).trans
      (B.product_global A hc G F).symm)

theorem product_assoc (A B D : Presentation C) :
    ((A.product B).product D).toGlobal = (A.product (B.product D)).toGlobal := by
  let W := (A.product B).commonOpen D
  let hc := (A.product B).commonCover D
  let F := Refinement.comp C (A.leftRefinement B) ((A.product B).leftRefinement D)
  let G := Refinement.comp C (A.rightRefinement B) ((A.product B).leftRefinement D)
  let H := (A.product B).rightRefinement D
  let FG := A.productRefinement B hc F G
  let GH := B.productRefinement D hc G H
  refine ((A.product B).product_global D hc FG H).trans ?_
  refine Eq.trans ?_ (A.product_global (B.product D) hc F GH).symm
  apply congrArg (globalOfClass C W hc)
  change classOf C W ((A.productRefinement B hc F G).pullCocycle (A.product B).cocycle) * _ =
    _ * classOf C W ((B.productRefinement D hc G H).pullCocycle (B.product D).cocycle)
  rw [productRefinement_pull, productRefinement_pull, map_mul, map_mul, mul_assoc]

end Presentation

def identityRefinement {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) :
    Descent.Refinement C (Presentation.identity C).opens W where
  source _ := ()
  subordinate _ := le_top
  covers := hc

theorem globalOfClass_one {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) :
    globalOfClass C W hc 1 = (Presentation.identity C).toGlobal := by
  have h := (Presentation.identity C).globalOfClass_refine hc (identityRefinement C W hc)
  simpa only [Presentation.identity, map_one] using h

namespace Presentation
variable {C}

theorem identity_product (A : Presentation C) :
    ((identity C).product A).toGlobal = A.toGlobal := by
  have h := (identity C).product_global A A.covers
    (identityRefinement C A.opens A.covers) (Refinement.refl C A.opens A.covers)
  have hh : ((identity C).product A).toGlobal =
      globalOfClass C A.opens A.covers (classOf C A.opens A.cocycle) := by
    simpa only [identity, map_one, one_mul, Refinement.refl_pull] using h
  exact hh.trans (by
    simpa only [Refinement.refl_pull] using
      A.globalOfClass_refine A.covers (Refinement.refl C A.opens A.covers))

theorem inverse_product (A : Presentation C) :
    (A.inverse.product A).toGlobal = (identity C).toGlobal := by
  have h := A.inverse.product_global A A.covers
    (Refinement.refl C A.opens A.covers) (Refinement.refl C A.opens A.covers)
  refine h.trans ?_
  change globalOfClass C A.opens A.covers
    (classOf C A.opens ((Refinement.refl C A.opens A.covers).pullCocycle A.cocycle⁻¹) *
      classOf C A.opens ((Refinement.refl C A.opens A.covers).pullCocycle A.cocycle)) = _
  rw [Refinement.refl_pull, Refinement.refl_pull, map_inv, inv_mul_cancel]
  exact globalOfClass_one C A.opens A.covers

end Presentation

instance globalMul : Mul (GlobalClass C) where
  mul := Quotient.lift₂ (fun A B => (A.product B).toGlobal)
    (fun _ _ _ _ hA hB => Presentation.product_congr hA hB)

instance globalOne : One (GlobalClass C) := ⟨(Presentation.identity C).toGlobal⟩

instance globalInv : Inv (GlobalClass C) where
  inv := Quotient.lift (fun A => A.inverse.toGlobal) (fun _ _ h => Presentation.inverse_congr h)

instance globalCommGroup : CommGroup (GlobalClass C) where
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro A B D
    exact Presentation.product_assoc A B D
  one_mul x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Presentation.identity_product A
  mul_one x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact (Presentation.product_comm A (Presentation.identity C)).trans (Presentation.identity_product A)
  inv_mul_cancel x := by
    refine Quotient.inductionOn x ?_
    intro A
    exact Presentation.inverse_product A
  mul_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    exact Presentation.product_comm A B

theorem globalOfClass_mul {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r)
    (x y : Class C W) : globalOfClass C W hc (x * y) = globalOfClass C W hc x * globalOfClass C W hc y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  let A : Presentation C := ⟨R, W, hc, a⟩
  let B : Presentation C := ⟨R, W, hc, b⟩
  have h : (A.product B).toGlobal = globalOfClass C W hc (classOf C W a * classOf C W b) := by
    simpa only [A, B, Refinement.refl_pull] using
      A.product_global B hc (Refinement.refl C W hc) (Refinement.refl C W hc)
  have ha : globalOfClass C W hc (classOf C W a) = A.toGlobal := by
    simpa only [A, Refinement.refl_pull] using A.globalOfClass_refine hc (Refinement.refl C W hc)
  have hb : globalOfClass C W hc (classOf C W b) = B.toGlobal := by
    simpa only [B, Refinement.refl_pull] using B.globalOfClass_refine hc (Refinement.refl C W hc)
  change globalOfClass C W hc (classOf C W a * classOf C W b) =
    globalOfClass C W hc (classOf C W a) * globalOfClass C W hc (classOf C W b)
  rw [ha, hb]
  exact h.symm

def globalClassHom {R : Type} (W : R → Opens C) (hc : ∀ p : C, ∃ r, p ∈ W r) :
    Class C W →* GlobalClass C where
  toFun := globalOfClass C W hc
  map_one' := globalOfClass_one C W hc
  map_mul' := globalOfClass_mul C W hc

end
end Ueda.OrdinaryGluing.Cech
