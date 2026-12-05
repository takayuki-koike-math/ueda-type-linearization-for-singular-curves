module

public import UedaTypeLinearization.Formal.FramedSheafDescent

/-! Every naturally locally free rank-one sheaf is represented by an actual unit cocycle. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option Elab.async false

def presheafIsoOfEquivs {Y : Type} [TopologicalSpace Y]
    (Q : (Opens Y)ᵒᵖ ⥤ RingCat) (M N : PresheafOfModules Q)
    (e : ∀ U, M.obj U ≃ₗ[Q.obj U] N.obj U)
    (h : ∀ {U V} (i : U ⟶ V) (m : M.obj U), N.map i (e U m) = e V (M.map i m)) : M ≅ N :=
  PresheafOfModules.isoMk (fun U => (e U).toModuleIso) (by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact (h i m).symm)

variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C}
  {M : SheafOfModules.{0} (sectionRingSheaf (E := E) C)}

namespace LocalBasisData
variable (B : LocalBasis C W M)

theorem coordinates_naturality {U V : Opens C} (i : U ⟶ V) (m : M.val.obj (op V)) :
    Descent.restrict C W B.transitions i (B.coordinates V m) =
      B.coordinates U (M.val.map i.op m) := by
  apply Subtype.ext
  funext r
  let j : U ⊓ W r ⟶ V ⊓ W r := homOfLE (fun _ h => ⟨i.le h.1, h.2⟩)
  exact (B.inverse_natural r inf_le_right j _).trans
    (congrArg (B.equiv r (U ⊓ W r) inf_le_right).symm
      ((moduleRestriction_comp j (homOfLE inf_le_left) m).trans
        (moduleRestriction_comp (homOfLE inf_le_left) i m).symm))

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)

def descentPresheafIso : M.val ≅ Descent.modulePresheaf C W B.transitions :=
  presheafIsoOfEquivs (sectionRingPresheaf (E := E) C) M.val
    (Descent.modulePresheaf C W B.transitions) (fun U => B.descentEquiv hcover U.unop)
    (fun i m => B.coordinates_naturality i.unop m)

def descentSheafIso : M ≅ Descent.moduleSheaf C W B.transitions where
  hom := ⟨(B.descentPresheafIso hcover).hom⟩
  inv := ⟨(B.descentPresheafIso hcover).inv⟩
  hom_inv_id := by apply SheafOfModules.hom_ext; exact (B.descentPresheafIso hcover).hom_inv_id
  inv_hom_id := by apply SheafOfModules.hom_ext; exact (B.descentPresheafIso hcover).inv_hom_id

theorem recovered_class (hM : LocallyRankOne C M) :
    Cech.toLineClass C W hcover (Cech.classOf C W B.cocycle) =
      (Quotient.mk (lineIsoSetoid (E := E) C) ⟨M, hM⟩ : LineClass (E := E) C) :=
  Quotient.sound ⟨(B.descentSheafIso hcover).symm⟩

include hcover in
theorem same_cover_class_independent (B' : LocalBasis C W M) :
    Cech.classOf C W B.cocycle = Cech.classOf C W B'.cocycle :=
  (Cech.class_eq_iff_sheafIso C W B.cocycle B'.cocycle).mpr
    ⟨(B.descentSheafIso hcover).symm ≪≫ B'.descentSheafIso hcover⟩

end LocalBasisData

theorem locallyRankOne_iff_cocycle_presentation (M : SheafOfModules.{0} (sectionRingSheaf (E := E) C)) :
    LocallyRankOne C M ↔ ∃ R : Type, ∃ W : R → Opens C,
      (∀ p : C, ∃ r, p ∈ W r) ∧ ∃ a : Cech.Cocycle (E := E) C W,
        Nonempty (M ≅ Descent.moduleSheaf C W a.val) := by
  constructor
  · rintro ⟨R, W, hc, ⟨B⟩⟩
    exact ⟨R, W, hc, B.cocycle, ⟨B.descentSheafIso hc⟩⟩
  · rintro ⟨R, W, hc, a, ⟨e⟩⟩
    let D := Descent.localBasis C W a.val a.property
    refine ⟨R, W, hc, ⟨{ equiv := ?_, natural := ?_ }⟩⟩
    · intro r U hU
      exact (D.equiv r U hU).trans
        (((SheafOfModules.evaluation (R := sectionRingSheaf (E := E) C) (op U)).mapIso e.symm).toLinearEquiv)
    · intro r U V hV i b
      have h := PresheafOfModules.naturality_apply e.inv.val i.op (D.equiv r V hV b)
      exact h.symm.trans (congrArg (e.inv.val.app (op U)) (D.natural r hV i b))

theorem every_lineClass_has_cech_representative (L : LineClass.{0} (E := E) C) :
    ∃ R : Type, ∃ W : R → Opens C, ∃ hc : ∀ p : C, ∃ r, p ∈ W r,
      ∃ a : Cech.Class (E := E) C W, Cech.toLineClass C W hc a = L := by
  refine Quotient.inductionOn L ?_
  intro M
  obtain ⟨R, W, hc, ⟨B⟩⟩ := M.property
  exact ⟨R, W, hc, Cech.classOf C W B.cocycle, B.recovered_class hc M.property⟩

end
end Ueda.Formal
