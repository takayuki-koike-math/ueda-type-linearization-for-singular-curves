module

public import UedaTypeLinearization.Formal.TensorSections
public import UedaTypeLinearization.Formal.LocalHomGluing

/-! The sheaf with product cocycle satisfies the tensor product universal property. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff TensorProduct
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option Elab.async false

structure BilinearData {Y : Type} [TopologicalSpace Y]
    (Q : (Opens Y)ᵒᵖ ⥤ CommRingCat)
    (M N P : PresheafOfModules (Q ⋙ forget₂ CommRingCat RingCat)) where
  app : ∀ U : Opens Y, M.obj (op U) →ₗ[Q.obj (op U)]
    N.obj (op U) →ₗ[Q.obj (op U)] P.obj (op U)
  natural : ∀ {U V : Opens Y} (i : U ⟶ V) (m : M.obj (op V)) (n : N.obj (op V)),
    P.map i.op (app V m n) = app U (M.map i.op m) (N.map i.op n)

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X)

def sectionCommRingPresheaf : (Opens C)ᵒᵖ ⥤ CommRingCat where
  obj U := CommRingCat.of (SectionRing (E := E) C U.unop)
  map i := CommRingCat.ofHom (sectionRingRestriction (E := E) C i.unop)
  map_id _ := by ext a n p; rfl
  map_comp _ _ := by ext a n p; rfl

abbrev SheafBilinear (M N P : SheafOfModules.{0} (sectionRingSheaf (E := E) C)) :=
  BilinearData (sectionCommRingPresheaf (E := E) C) M.val N.val P.val

def IsTensorPairing {M N T : SheafOfModules.{0} (sectionRingSheaf (E := E) C)}
    (μ : SheafBilinear C M N T) : Prop :=
  ∀ (P : SheafOfModules.{0} (sectionRingSheaf (E := E) C)) (B : SheafBilinear C M N P),
    ∃! h : T ⟶ P, ∀ U m n, h.val.app (op U) (μ.app U m n) = B.app U m n

namespace Descent
variable (W : R → Opens C) (a b : Cech.Cocycle (E := E) C W)

def multiplication : SheafBilinear C (moduleSheaf C W a.val) (moduleSheaf C W b.val)
    (moduleSheaf C W (a * b).val) where
  app := multiplyBilinear C W a b
  natural i f g := multiply_restrict C W a b i f g

theorem locally_pure_product (r : R) (U : Opens C) (hU : U ≤ W r)
    (q : Sections C W (a * b).val U) :
    ∃ f g, multiply C W a b U f g = q := by
  let e := localOnEquiv C W (a * b).val (a * b).property r U hU
  refine ⟨localOnEquiv C W a.val a.property r U hU 1,
    localOnEquiv C W b.val b.property r U hU (e.symm q), ?_⟩
  rw [multiply_local, one_mul]
  exact e.apply_symm_apply q

variable {P : SheafOfModules.{0} (sectionRingSheaf (E := E) C)}
  (B : SheafBilinear C (moduleSheaf C W a.val) (moduleSheaf C W b.val) P)

def tensorLocalFactor (r : R) (U : Opens C) (hU : U ≤ W r) :
    Sections C W (a * b).val U →ₗ[SectionRing (E := E) C U] P.val.obj (op U) :=
  (TensorProduct.lift (B.app U)).comp (localTensorEquiv C W a b r U hU).symm.toLinearMap

theorem tensorLocalFactor_product (r : R) (U : Opens C) (hU : U ≤ W r)
    (f : Sections C W a.val U) (g : Sections C W b.val U) :
    tensorLocalFactor C W a b B r U hU (multiply C W a b U f g) = B.app U f g := by
  have he : localTensorEquiv C W a b r U hU (f ⊗ₜ[SectionRing (E := E) C U] g) =
      multiply C W a b U f g :=
    congrArg (fun h : _ →ₗ[SectionRing (E := E) C U] _ => h (f ⊗ₜ[SectionRing (E := E) C U] g))
      (localTensorEquiv_eq C W a b r U hU)
  change TensorProduct.lift (B.app U) ((localTensorEquiv C W a b r U hU).symm
    (multiply C W a b U f g)) = _
  rw [← he, LinearEquiv.symm_apply_apply]
  rfl

theorem tensorLocalFactor_natural (r s : R) {U V : Opens C}
    (hV : V ≤ W r) (hU : U ≤ W s) (i : U ⟶ V) (q : Sections C W (a * b).val V) :
    P.val.map i.op (tensorLocalFactor C W a b B r V hV q) =
      tensorLocalFactor C W a b B s U hU (restrict C W (a * b).val i q) := by
  obtain ⟨f, g, rfl⟩ := locally_pure_product C W a b r V hV q
  rw [tensorLocalFactor_product, multiply_restrict, tensorLocalFactor_product]
  exact B.natural i f g

def tensorLocalHom : LocalHomData (moduleSheaf C W (a * b).val) P W where
  map := tensorLocalFactor C W a b B
  natural := tensorLocalFactor_natural C W a b B

variable (hc : ∀ p : C, ∃ r, p ∈ W r)

def tensorFactor : moduleSheaf C W (a * b).val ⟶ P := (tensorLocalHom C W a b B).hom hc

theorem tensorFactor_local (r : R) (U : Opens C) (hU : U ≤ W r)
    (q : Sections C W (a * b).val U) :
    (tensorFactor C W a b B hc).val.app (op U) q = tensorLocalFactor C W a b B r U hU q :=
  (tensorLocalHom C W a b B).glue_eq hc r U hU q

theorem tensorFactor_product (U : Opens C)
    (f : Sections C W a.val U) (g : Sections C W b.val U) :
    (tensorFactor C W a b B hc).val.app (op U) (multiply C W a b U f g) = B.app U f g := by
  apply (LocalHomData.targetSheaf (N := P)).eq_of_locally_eq' (fun r => U ⊓ W r) U
    (fun _ => homOfLE inf_le_left) (LocalHomData.cover hc U)
  intro r
  let i : U ⊓ W r ⟶ U := homOfLE inf_le_left
  change P.val.map i.op ((tensorFactor C W a b B hc).val.app (op U) (multiply C W a b U f g)) =
    P.val.map i.op (B.app U f g)
  refine (PresheafOfModules.naturality_apply (tensorFactor C W a b B hc).val i.op
    (multiply C W a b U f g)).symm.trans ?_
  exact (congrArg (fun q : Sections C W (a * b).val (U ⊓ W r) =>
      (tensorFactor C W a b B hc).val.app (op (U ⊓ W r)) q)
    (multiply_restrict C W a b i f g)).trans
    ((tensorFactor_local C W a b B hc r _ inf_le_right _).trans
      ((tensorLocalFactor_product C W a b B r _ inf_le_right _ _).trans
        (B.natural i f g).symm))

theorem tensorFactor_unique (h : moduleSheaf C W (a * b).val ⟶ P)
    (hh : ∀ U f g, h.val.app (op U) (multiply C W a b U f g) = B.app U f g) :
    h = tensorFactor C W a b B hc := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply (LocalHomData.targetSheaf (N := P)).eq_of_locally_eq' (fun r => U.unop ⊓ W r) U.unop
    (fun _ => homOfLE inf_le_left) (LocalHomData.cover hc U.unop)
  intro r
  let i : U.unop ⊓ W r ⟶ U.unop := homOfLE inf_le_left
  change P.val.map i.op (h.val.app U q) =
    P.val.map i.op ((tensorFactor C W a b B hc).val.app U q)
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  obtain ⟨f, g, he⟩ := locally_pure_product C W a b r (U.unop ⊓ W r) inf_le_right
    (restrict C W (a * b).val i q)
  exact (congrArg (fun z : Sections C W (a * b).val (U.unop ⊓ W r) =>
    h.val.app (op (U.unop ⊓ W r)) z) he.symm).trans
    ((hh _ f g).trans ((tensorFactor_product C W a b B hc _ f g).symm.trans
      (congrArg (fun z : Sections C W (a * b).val (U.unop ⊓ W r) =>
        (tensorFactor C W a b B hc).val.app (op (U.unop ⊓ W r)) z) he)))

include hc in
theorem multiplication_isTensor : IsTensorPairing C (multiplication C W a b) := by
  intro P B
  exact ⟨tensorFactor C W a b B hc, tensorFactor_product C W a b B hc,
    fun h hh => tensorFactor_unique C W a b B hc h hh⟩

end Descent
end
end Ueda.Formal
