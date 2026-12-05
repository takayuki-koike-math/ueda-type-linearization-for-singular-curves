module

public import UedaTypeLinearization.FormalGlobalCechAssembly
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Multiplication of actual twisted sections, and the local tensor-product isomorphism. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff TensorProduct
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false

def rankOneTensorEquiv {A M N P : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]
    (e : A ≃ₗ[A] M) (f : A ≃ₗ[A] N) (g : A ≃ₗ[A] P) :
    M ⊗[A] N ≃ₗ[A] P :=
  (TensorProduct.congr e.symm f.symm).trans ((TensorProduct.lid A A).trans g)

theorem rankOneTensorEquiv_tmul {A M N P : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]
    (e : A ≃ₗ[A] M) (f : A ≃ₗ[A] N) (g : A ≃ₗ[A] P) (a b : A) :
    rankOneTensorEquiv e f g (e a ⊗ₜ[A] f b) = g (a * b) := by
  simp [rankOneTensorEquiv]

namespace Descent
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (a b : Cech.Cocycle (E := E) C W)

def multiply (U : Opens C) (f : Sections C W a.val U) (g : Sections C W b.val U) :
    Sections C W (a * b).val U :=
  ⟨fun r => f.val r * g.val r, by
    intro r s p hr hs n
    change (unitJetAt (E := E) (a.val r s) n ⟨p, hr.2, hs.2⟩ *
      unitJetAt (E := E) (b.val r s) n ⟨p, hr.2, hs.2⟩) *
      ((((f.val r).val n).val ⟨p, hr⟩) * (((g.val r).val n).val ⟨p, hr⟩)) =
      (((f.val s).val n).val ⟨p, hs⟩) * (((g.val s).val n).val ⟨p, hs⟩)
    rw [mul_mul_mul_comm]
    exact congrArg₂ (· * ·) (f.property r s p hr hs n) (g.property r s p hr hs n)⟩

def multiplyBilinear (U : Opens C) :
    Sections C W a.val U →ₗ[SectionRing (E := E) C U]
      Sections C W b.val U →ₗ[SectionRing (E := E) C U] Sections C W (a * b).val U where
  toFun f := {
    toFun := multiply C W a b U f
    map_add' g h := by
      apply Subtype.ext; funext r; exact mul_add _ _ _
    map_smul' c g := by
      apply Subtype.ext; funext r
      change f.val r * (_ * g.val r) = _ * (f.val r * g.val r)
      exact mul_left_comm _ _ _ }
  map_add' f g := by
    apply LinearMap.ext; intro h
    apply Subtype.ext; funext r; exact add_mul _ _ _
  map_smul' c f := by
    apply LinearMap.ext; intro g
    apply Subtype.ext; funext r
    change (_ * f.val r) * g.val r = _ * (f.val r * g.val r)
    exact mul_assoc _ _ _

def tensorMap (U : Opens C) :
    Sections C W a.val U ⊗[SectionRing (E := E) C U] Sections C W b.val U →ₗ[SectionRing (E := E) C U]
      Sections C W (a * b).val U := TensorProduct.lift (multiplyBilinear C W a b U)

theorem tensorMap_tmul (U : Opens C) (f : Sections C W a.val U) (g : Sections C W b.val U) :
    tensorMap C W a b U (f ⊗ₜ[SectionRing (E := E) C U] g) = multiply C W a b U f g := rfl

theorem multiply_restrict {U V : Opens C} (i : U ⟶ V)
    (f : Sections C W a.val V) (g : Sections C W b.val V) :
    restrict C W (a * b).val i (multiply C W a b V f g) =
      multiply C W a b U (restrict C W a.val i f) (restrict C W b.val i g) := rfl

theorem multiply_local (r : R) (U : Opens C) (hU : U ≤ W r)
    (x y : SectionRing (E := E) C U) :
    multiply C W a b U (localOnEquiv C W a.val a.property r U hU x)
      (localOnEquiv C W b.val b.property r U hU y) =
      localOnEquiv C W (a * b).val (a * b).property r U hU (x * y) := by
  apply Subtype.ext
  funext s
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  exact mul_mul_mul_comm _ _ _ _

def localTensorEquiv (r : R) (U : Opens C) (hU : U ≤ W r) :
    Sections C W a.val U ⊗[SectionRing (E := E) C U] Sections C W b.val U ≃ₗ[SectionRing (E := E) C U]
      Sections C W (a * b).val U :=
  rankOneTensorEquiv (A := SectionRing (E := E) C U)
    (localOnEquiv C W a.val a.property r U hU)
    (localOnEquiv C W b.val b.property r U hU)
    (localOnEquiv C W (a * b).val (a * b).property r U hU)

theorem localTensorEquiv_eq (r : R) (U : Opens C) (hU : U ≤ W r) :
    (localTensorEquiv C W a b r U hU).toLinearMap = tensorMap C W a b U := by
  apply TensorProduct.ext
  apply LinearMap.ext; intro f
  apply LinearMap.ext; intro g
  obtain ⟨x, rfl⟩ := (localOnEquiv C W a.val a.property r U hU).surjective f
  obtain ⟨y, rfl⟩ := (localOnEquiv C W b.val b.property r U hU).surjective g
  exact (rankOneTensorEquiv_tmul _ _ _ x y).trans (multiply_local C W a b r U hU x y).symm

theorem tensorMap_locally_bijective (r : R) (U : Opens C) (hU : U ≤ W r) :
    Function.Bijective (tensorMap C W a b U) := by
  rw [← localTensorEquiv_eq C W a b r U hU]
  exact (localTensorEquiv C W a b r U hU).bijective

end Descent
end
end Ueda.Formal
