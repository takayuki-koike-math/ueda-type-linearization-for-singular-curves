module

public import UedaTypeLinearization.FormalGlobalCechAssembly

/-! Compatible linear maps on a cover glue to a genuine morphism of module sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option Elab.async false

variable {Y R : Type} [TopologicalSpace Y]
  {Q : TopCat.Sheaf RingCat (TopCat.of Y)}
  {M N : SheafOfModules.{0} Q} {W : R → Opens Y}

structure LocalHomData (M N : SheafOfModules.{0} Q) (W : R → Opens Y) where
  map : ∀ r U, U ≤ W r → M.val.obj (op U) →ₗ[Q.obj.obj (op U)] N.val.obj (op U)
  natural : ∀ r s {U V : Opens Y} (hV : V ≤ W r) (hU : U ≤ W s)
    (i : U ⟶ V) (m : M.val.obj (op V)),
    N.val.map i.op (map r V hV m) = map s U hU (M.val.map i.op m)

namespace LocalHomData
variable (L : LocalHomData M N W) (hc : ∀ p : Y, ∃ r, p ∈ W r)

def targetSheaf : TopCat.Sheaf Ab (TopCat.of Y) := ⟨N.val.presheaf, N.isSheaf⟩

include hc in
theorem cover (U : Opens Y) : U ≤ ⨆ r, U ⊓ W r := by
  intro p hp
  obtain ⟨r, hr⟩ := hc p
  exact Opens.mem_iSup.mpr ⟨r, hp, hr⟩

def locals (U : Opens Y) (m : M.val.obj (op U)) (r : R) :
    N.val.obj (op (U ⊓ W r)) :=
  L.map r _ inf_le_right (M.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op m)

theorem locals_compatible (U : Opens Y) (m : M.val.obj (op U)) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of Y) N.val.presheaf (fun r => U ⊓ W r)
      (L.locals U m) := by
  intro r s
  let V : Opens Y := (U ⊓ W r) ⊓ (U ⊓ W s)
  have h : V ≤ W r := inf_le_left.trans inf_le_right
  exact (L.natural r r inf_le_right h (homOfLE inf_le_left) _).trans
    ((congrArg (L.map r V h)
      (ConcreteCategory.congr_hom (M.val.presheaf.map_comp
        (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op
        (homOfLE (show V ≤ U ⊓ W r from inf_le_left)).op) m).symm).trans
      ((congrArg (L.map r V h)
        (ConcreteCategory.congr_hom (M.val.presheaf.map_comp
          (homOfLE (show U ⊓ W s ≤ U from inf_le_left)).op
          (homOfLE (show V ≤ U ⊓ W s from inf_le_right)).op) m)).trans
        (L.natural s r inf_le_right h (homOfLE inf_le_right) _).symm))

include hc in
theorem exists_glue (U : Opens Y) (m : M.val.obj (op U)) :
    ∃ n : N.val.obj (op U), ∀ r,
      N.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op n = L.locals U m r := by
  let sf : ∀ r, (targetSheaf (N := N)).obj.obj (op (U ⊓ W r)) := L.locals U m
  have hs : TopCat.Presheaf.IsCompatible (X := TopCat.of Y)
      (targetSheaf (N := N)).obj (fun r => U ⊓ W r) sf := L.locals_compatible U m
  obtain ⟨n, hn, _⟩ := (targetSheaf (N := N)).existsUnique_gluing' (fun r => U ⊓ W r) U
    (fun _ => homOfLE inf_le_left) (cover hc U) sf hs
  exact ⟨n, hn⟩

def glue (U : Opens Y) (m : M.val.obj (op U)) : N.val.obj (op U) :=
  (L.exists_glue hc U m).choose

theorem glue_restrict (U : Opens Y) (m : M.val.obj (op U)) (r : R) :
    N.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op (L.glue hc U m) =
      L.locals U m r := (L.exists_glue hc U m).choose_spec r

theorem glue_eq (r : R) (U : Opens Y) (hU : U ≤ W r) (m : M.val.obj (op U)) :
    L.glue hc U m = L.map r U hU m := by
  apply (targetSheaf (N := N)).eq_of_locally_eq' (fun s => U ⊓ W s) U
    (fun _ => homOfLE inf_le_left) (cover hc U)
  intro s
  exact (L.glue_restrict hc U m s).trans
    (L.natural r s hU inf_le_right (homOfLE inf_le_left) m).symm

def linear (U : Opens Y) : M.val.obj (op U) →ₗ[Q.obj.obj (op U)] N.val.obj (op U) where
  toFun := L.glue hc U
  map_add' m n := by
    apply (targetSheaf (N := N)).eq_of_locally_eq' (fun s => U ⊓ W s) U
      (fun _ => homOfLE inf_le_left) (cover hc U)
    intro s
    change N.val.map _ (L.glue hc U (m + n)) = N.val.map _ (L.glue hc U m + L.glue hc U n)
    rw [L.glue_restrict, map_add, L.glue_restrict, L.glue_restrict]
    exact (congrArg (L.map s _ inf_le_right) (map_add _ m n)).trans (map_add _ _ _)
  map_smul' a m := by
    apply (targetSheaf (N := N)).eq_of_locally_eq' (fun s => U ⊓ W s) U
      (fun _ => homOfLE inf_le_left) (cover hc U)
    intro s
    change N.val.map _ (L.glue hc U (a • m)) = N.val.map _ (a • L.glue hc U m)
    rw [L.glue_restrict, N.val.map_smul, L.glue_restrict]
    exact (congrArg (L.map s _ inf_le_right) (M.val.map_smul _ a m)).trans (map_smul _ _ _)

theorem linear_natural {U V : Opens Y} (i : U ⟶ V) (m : M.val.obj (op V)) :
    N.val.map i.op (L.linear hc V m) = L.linear hc U (M.val.map i.op m) := by
  apply (targetSheaf (N := N)).eq_of_locally_eq' (fun s => U ⊓ W s) U
    (fun _ => homOfLE inf_le_left) (cover hc U)
  intro s
  let j : U ⊓ W s ⟶ V ⊓ W s := homOfLE (fun _ h => ⟨i.le h.1, h.2⟩)
  have hn := ConcreteCategory.congr_hom (N.val.presheaf.map_comp
    (homOfLE (show V ⊓ W s ≤ V from inf_le_left)).op j.op) (L.glue hc V m)
  have hn' := ConcreteCategory.congr_hom (N.val.presheaf.map_comp i.op
    (homOfLE (show U ⊓ W s ≤ U from inf_le_left)).op) (L.glue hc V m)
  change N.val.map (homOfLE (show U ⊓ W s ≤ U from inf_le_left)).op
    (N.val.map i.op (L.glue hc V m)) =
    N.val.map (homOfLE (show U ⊓ W s ≤ U from inf_le_left)).op (L.glue hc U (M.val.map i.op m))
  refine hn'.symm.trans (hn.trans ?_)
  exact (congrArg (fun n : N.val.obj (op (V ⊓ W s)) => N.val.map j.op n)
    (L.glue_restrict hc V m s)).trans
    ((L.natural s s inf_le_right inf_le_right j _).trans
      ((congrArg (L.map s _ inf_le_right)
        ((ConcreteCategory.congr_hom (M.val.presheaf.map_comp
          (homOfLE (show V ⊓ W s ≤ V from inf_le_left)).op j.op) m).symm.trans
          (ConcreteCategory.congr_hom (M.val.presheaf.map_comp i.op
            (homOfLE (show U ⊓ W s ≤ U from inf_le_left)).op) m))).trans
        (L.glue_restrict hc U (M.val.map i.op m) s).symm))

def hom : M ⟶ N where
  val := {
    app := fun U => ModuleCat.ofHom (L.linear hc U.unop)
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact (L.linear_natural hc i.unop m).symm }

end LocalHomData
end
end Ueda.Formal
