module

public import UedaTypeLinearization.NormalFlatEntryAssembly

/-! Equal transition coefficients give a genuine sheaf isomorphism.
The construction works for arbitrary ring sheaves and all subopens. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {Y R : Type} [TopologicalSpace Y]
  {Q : TopCat.Sheaf RingCat (TopCat.of Y)}
  {M N : SheafOfModules.{0} Q} {W : R → Opens Y}

abbrev Basis (M : SheafOfModules.{0} Q) (W : R → Opens Y) :=
  Formal.LocalBasisData Q.obj M.val W

def SameTransitions (B : Basis M W) (D : Basis N W) : Prop :=
  ∀ r s U (hr : U ≤ W r) (hs : U ≤ W s),
    (B.equiv s U hs).symm (B.equiv r U hr 1) =
      (D.equiv s U hs).symm (D.equiv r U hr 1)

theorem sameTransitions_symm {B : Basis M W} {D : Basis N W}
    (h : SameTransitions B D) : SameTransitions D B := fun r s U hr hs => (h r s U hr hs).symm

namespace Basis
variable (B : Basis M W) (D : Basis N W) (h : SameTransitions B D)

theorem inverse_restrict (r : R) {U V : Opens Y} (hV : V ≤ W r) (i : U ⟶ V)
    (m : M.val.obj (op V)) :
    Q.obj.map i.op ((B.equiv r V hV).symm m) =
      (B.equiv r U (i.le.trans hV)).symm (M.val.map i.op m) := by
  apply (B.equiv r U (i.le.trans hV)).injective
  exact (B.natural r hV i _).symm.trans
    ((congrArg (M.val.map i.op) ((B.equiv r V hV).apply_symm_apply m)).trans
      ((B.equiv r U (i.le.trans hV)).apply_symm_apply _).symm)

def localMap (r : R) (U : Opens Y) (hU : U ≤ W r) :
    M.val.obj (op U) →ₗ[Q.obj.obj (op U)] N.val.obj (op U) :=
  (D.equiv r U hU).toLinearMap.comp (B.equiv r U hU).symm.toLinearMap

include h in
theorem localMap_independent (r s : R) (U : Opens Y) (hr : U ≤ W r) (hs : U ≤ W s)
    (m : M.val.obj (op U)) : B.localMap D r U hr m = B.localMap D s U hs m := by
  obtain ⟨a, rfl⟩ := (B.equiv r U hr).surjective m
  change D.equiv r U hr ((B.equiv r U hr).symm (B.equiv r U hr a)) =
    D.equiv s U hs ((B.equiv s U hs).symm (B.equiv r U hr a))
  rw [LinearEquiv.symm_apply_apply]
  have hb : B.equiv r U hr a = a • B.equiv r U hr 1 := by
    simpa only [smul_eq_mul, mul_one] using (B.equiv r U hr).map_smul a 1
  have hd : D.equiv r U hr a = a • D.equiv r U hr 1 := by
    simpa only [smul_eq_mul, mul_one] using (D.equiv r U hr).map_smul a 1
  rw [hb, LinearEquiv.map_smul, h r s U hr hs, LinearEquiv.map_smul,
    LinearEquiv.apply_symm_apply, hd]

def comparisonData : Formal.LocalHomData M N W where
  map := B.localMap D
  natural r s U V hV hU i m := by
    change N.val.map i.op (D.equiv r _ hV ((B.equiv r _ hV).symm m)) = _
    exact (D.natural r hV i _).trans
      ((congrArg (D.equiv r _ (i.le.trans hV)) (B.inverse_restrict r hV i m)).trans
        (B.localMap_independent D h r s _ (i.le.trans hV) hU _))

variable (hc : ∀ y : Y, ∃ r, y ∈ W r)

def comparisonHom : M ⟶ N := (B.comparisonData D h).hom hc

theorem comparisonHom_local (r : R) (U : Opens Y) (hU : U ≤ W r)
    (m : M.val.obj (op U)) :
    (B.comparisonHom D h hc).val.app (op U) m = B.localMap D r U hU m :=
  (B.comparisonData D h).glue_eq hc r U hU m

theorem comparisonHom_inverse :
    B.comparisonHom D h hc ≫ D.comparisonHom B (sameTransitions_symm h) hc = 𝟙 M := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let S : TopCat.Sheaf Ab (TopCat.of Y) := ⟨M.val.presheaf, M.isSheaf⟩
  apply S.eq_of_locally_eq' (fun r => U.unop ⊓ W r) U.unop
    (fun _ => homOfLE inf_le_left) (Formal.LocalHomData.cover hc U.unop)
  intro r
  let i : U.unop ⊓ W r ⟶ U.unop := homOfLE inf_le_left
  change M.val.map i.op ((D.comparisonHom B (sameTransitions_symm h) hc).val.app U
    ((B.comparisonHom D h hc).val.app U m)) = M.val.map i.op m
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
    B.comparisonHom_local D h hc r _ inf_le_right,
    D.comparisonHom_local B (sameTransitions_symm h) hc r _ inf_le_right]
  change B.equiv r _ inf_le_right ((D.equiv r _ inf_le_right).symm
    (D.equiv r _ inf_le_right ((B.equiv r _ inf_le_right).symm _))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

def comparisonIso : M ≅ N where
  hom := B.comparisonHom D h hc
  inv := D.comparisonHom B (sameTransitions_symm h) hc
  hom_inv_id := B.comparisonHom_inverse D h hc
  inv_hom_id := D.comparisonHom_inverse B (sameTransitions_symm h) hc

theorem comparisonIso_frame (r : R) (U : Opens Y) (hU : U ≤ W r)
    (a : Q.obj.obj (op U)) :
    (B.comparisonIso D h hc).hom.val.app (op U) (B.equiv r U hU a) = D.equiv r U hU a := by
  rw [show (B.comparisonIso D h hc).hom = B.comparisonHom D h hc from rfl,
    B.comparisonHom_local D h hc r U hU]
  exact congrArg (D.equiv r U hU) ((B.equiv r U hU).symm_apply_apply a)

end Basis
end
end Ueda.Ordinary
