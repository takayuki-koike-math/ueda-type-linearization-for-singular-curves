module

public import UedaTypeLinearization.OrdinaryGluing.FramedSheafDescent


/-! Every naturally locally free rank-one sheaf is represented by an actual unit cocycle. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 900000
set_option Elab.async false

variable {X R : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {W : R → Opens C}
  {M : SheafOfModules.{0} (sectionRingSheaf C)}

namespace LocalBasisData
variable (B : LocalBasis C W M)

theorem coordinates_naturality {U V : Opens C} (i : U ⟶ V) (m : M.val.obj (op V)) :
    Descent.restrict C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) i ((Ueda.OrdinaryGluing.LocalBasisData.coordinates B) V m) =
      (Ueda.OrdinaryGluing.LocalBasisData.coordinates B) U (M.val.map i.op m) := by
  apply Subtype.ext
  funext r
  let j : U ⊓ W r ⟶ V ⊓ W r := homOfLE (fun _ h => ⟨i.le h.1, h.2⟩)
  exact ((Ueda.OrdinaryGluing.LocalBasisData.inverse_natural B) r inf_le_right j _).trans
    (congrArg (B.equiv r (U ⊓ W r) inf_le_right).symm
      ((moduleRestriction_comp j (homOfLE inf_le_left) m).trans
        (moduleRestriction_comp (homOfLE inf_le_left) i m).symm))

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)

def descentPresheafIso : M.val ≅ Descent.modulePresheaf C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) :=
  Formal.presheafIsoOfEquivs (sectionRingPresheaf C) M.val
    (Descent.modulePresheaf C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B)) (fun U => (Ueda.OrdinaryGluing.LocalBasisData.descentEquiv B) hcover U.unop)
    (fun i m => (Ueda.OrdinaryGluing.LocalBasisData.coordinates_naturality B) i.unop m)

def descentSheafIso : M ≅ Descent.moduleSheaf C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) where
  hom := ⟨((Ueda.OrdinaryGluing.LocalBasisData.descentPresheafIso B) hcover).hom⟩
  inv := ⟨((Ueda.OrdinaryGluing.LocalBasisData.descentPresheafIso B) hcover).inv⟩
  hom_inv_id := by apply SheafOfModules.hom_ext; exact ((Ueda.OrdinaryGluing.LocalBasisData.descentPresheafIso B) hcover).hom_inv_id
  inv_hom_id := by apply SheafOfModules.hom_ext; exact ((Ueda.OrdinaryGluing.LocalBasisData.descentPresheafIso B) hcover).inv_hom_id

theorem recovered_class (hM : LocallyRankOne C M) :
    Cech.toLineClass C W hcover (Cech.classOf C W (Ueda.OrdinaryGluing.LocalBasisData.cocycle B)) =
      (Quotient.mk (lineIsoSetoid C) ⟨M, hM⟩ : LineClass C) :=
  Quotient.sound ⟨((Ueda.OrdinaryGluing.LocalBasisData.descentSheafIso B) hcover).symm⟩

include hcover in
theorem same_cover_class_independent (B' : LocalBasis C W M) :
    Cech.classOf C W (Ueda.OrdinaryGluing.LocalBasisData.cocycle B) = Cech.classOf C W (Ueda.OrdinaryGluing.LocalBasisData.cocycle B') :=
  (Cech.class_eq_iff_sheafIso C W (Ueda.OrdinaryGluing.LocalBasisData.cocycle B) (Ueda.OrdinaryGluing.LocalBasisData.cocycle B')).mpr
   ⟨((Ueda.OrdinaryGluing.LocalBasisData.descentSheafIso B) hcover).symm ≪≫ (Ueda.OrdinaryGluing.LocalBasisData.descentSheafIso B') hcover⟩

end LocalBasisData

theorem locallyRankOne_iff_cocycle_presentation (M : SheafOfModules.{0} (sectionRingSheaf C)) :
    LocallyRankOne C M ↔ ∃ R : Type, ∃ W : R → Opens C,
      (∀ p : C, ∃ r, p ∈ W r) ∧ ∃ a : Cech.Cocycle C W,
        Nonempty (M ≅ Descent.moduleSheaf C W a.val) := by
  constructor
  · rintro ⟨R, W, hc, ⟨B⟩⟩
    exact ⟨R, W, hc, (Ueda.OrdinaryGluing.LocalBasisData.cocycle B), ⟨(Ueda.OrdinaryGluing.LocalBasisData.descentSheafIso B) hc⟩⟩
  · rintro ⟨R, W, hc, a, ⟨e⟩⟩
    let D := Descent.localBasis C W a.val a.property
    refine ⟨R, W, hc, ⟨{ equiv := ?_, natural := ?_ }⟩⟩
    · intro r U hU
      exact (D.equiv r U hU).trans
        (((SheafOfModules.evaluation (R := sectionRingSheaf C) (op U)).mapIso e.symm).toLinearEquiv)
    · intro r U V hV i b
      have h := PresheafOfModules.naturality_apply e.inv.val i.op (D.equiv r V hV b)
      exact h.symm.trans (congrArg (e.inv.val.app (op U)) (D.natural r hV i b))

theorem every_lineClass_has_cech_representative (L : LineClass C) :
    ∃ R : Type, ∃ W : R → Opens C, ∃ hc : ∀ p : C, ∃ r, p ∈ W r,
      ∃ a : Cech.Class C W, Cech.toLineClass C W hc a = L := by
  refine Quotient.inductionOn L ?_
  intro M
  obtain ⟨R, W, hc, ⟨B⟩⟩ := M.property
  exact ⟨R, W, hc, Cech.classOf C W (Ueda.OrdinaryGluing.LocalBasisData.cocycle B), (Ueda.OrdinaryGluing.LocalBasisData.recovered_class B) hc M.property⟩

end
end Ueda.OrdinaryGluing
