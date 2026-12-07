module

public import UedaTypeLinearization.OrdinaryGluing.BasisTransitions


/-! A naturally locally based module sheaf is its actual cocycle descent sheaf. -/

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
  {M : SheafOfModules (sectionRingSheaf C)}

theorem moduleRestriction_comp {U V Z : Opens C} (i : U ⟶ V) (j : V ⟶ Z)
    (m : M.val.obj (op Z)) :
    M.val.map i.op (M.val.map j.op m) = M.val.map (i ≫ j).op m :=
  (ConcreteCategory.congr_hom (M.val.presheaf.map_comp j.op i.op) m).symm

namespace LocalBasisData
variable (B : LocalBasis C W M)

theorem inverse_natural (r : R) {U V : Opens C} (hV : V ≤ W r) (i : U ⟶ V)
    (m : M.val.obj (op V)) :
    sectionRingRestriction C i ((B.equiv r V hV).symm m) =
      (B.equiv r U (i.le.trans hV)).symm (M.val.map i.op m) := by
  apply (B.equiv r U (i.le.trans hV)).injective
  exact (B.natural r hV i _).symm.trans
    ((congrArg (M.val.map i.op) ((B.equiv r V hV).apply_symm_apply m)).trans
      ((B.equiv r U (i.le.trans hV)).apply_symm_apply _).symm)

def coordinatesValues (U : Opens C) (m : M.val.obj (op U)) (r : R) :
    SectionRing C (U ⊓ W r) :=
  (B.equiv r (U ⊓ W r) inf_le_right).symm
    (M.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op m)

theorem coordinates_restrict (U : Opens C) (m : M.val.obj (op U)) (r : R)
    (Q : Opens C) (hQ : Q ≤ U ⊓ W r) :
    sectionRingRestriction C (homOfLE hQ) ((Ueda.OrdinaryGluing.LocalBasisData.coordinatesValues B) U m r) =
      (B.equiv r Q (hQ.trans inf_le_right)).symm
        (M.val.map (homOfLE (hQ.trans inf_le_left)).op m) :=
  ((Ueda.OrdinaryGluing.LocalBasisData.inverse_natural B) r inf_le_right (homOfLE hQ) _).trans
    (congrArg (B.equiv r Q (hQ.trans inf_le_right)).symm
      (moduleRestriction_comp (homOfLE hQ) (homOfLE inf_le_left) m))

theorem coordinates_twisted (U : Opens C) (m : M.val.obj (op U)) :
    TwistedFamily C (Descent.onOpen C W U) (Descent.transitionOn C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) U)
      ((Ueda.OrdinaryGluing.LocalBasisData.coordinatesValues B) U m) := by
  intro r s p hr hs
  let Q : Opens C := (U ⊓ W r) ⊓ (U ⊓ W s)
  have hQr : Q ≤ W r := inf_le_left.trans inf_le_right
  have hQs : Q ≤ W s := inf_le_right.trans inf_le_right
  have he : ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s Q hQr hQs).val *
      sectionRingRestriction C (homOfLE (show Q ≤ U ⊓ W r from inf_le_left))
        ((Ueda.OrdinaryGluing.LocalBasisData.coordinatesValues B) U m r) =
      sectionRingRestriction C (homOfLE (show Q ≤ U ⊓ W s from inf_le_right))
        ((Ueda.OrdinaryGluing.LocalBasisData.coordinatesValues B) U m s) := by
    rw [(Ueda.OrdinaryGluing.LocalBasisData.coordinates_restrict B) U m r Q inf_le_left, (Ueda.OrdinaryGluing.LocalBasisData.coordinates_restrict B) U m s Q inf_le_right]
    apply (B.equiv s Q hQs).injective
    exact (Formal.frameChange_apply (A := SectionRing C Q) _ _ _).trans
      (((B.equiv r Q hQr).apply_symm_apply _).trans
        ((B.equiv s Q hQs).apply_symm_apply _).symm)
  rw [← (Ueda.OrdinaryGluing.LocalBasisData.transitions_restrict B) r s Q hQr hQs] at he
  exact congrArg (fun a : SectionRing C Q => a.val ⟨p, hr, hs⟩) he

def coordinates (U : Opens C) : M.val.obj (op U) →ₗ[SectionRing C U]
    Descent.Sections C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) U := by
  letI := familyModule C U (Descent.onOpen C W U) (fun _ => inf_le_left)
  exact {
    toFun m := ⟨(Ueda.OrdinaryGluing.LocalBasisData.coordinatesValues B) U m, (Ueda.OrdinaryGluing.LocalBasisData.coordinates_twisted B) U m⟩
    map_add' m l := by
      apply Subtype.ext
      funext r
      exact (congrArg (B.equiv r (U ⊓ W r) inf_le_right).symm
        ((M.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op).hom.map_add m l)).trans
          ((B.equiv r (U ⊓ W r) inf_le_right).symm.map_add _ _)
    map_smul' a m := by
      apply Subtype.ext
      funext r
      exact (congrArg (B.equiv r (U ⊓ W r) inf_le_right).symm
        ((M.val.map (homOfLE (show U ⊓ W r ≤ U from inf_le_left)).op).hom.map_smul a m)).trans
          ((B.equiv r (U ⊓ W r) inf_le_right).symm.map_smul _ _) }

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)

def abelianSheaf : TopCat.Sheaf Ab (TopCat.of C) := ⟨M.val.presheaf, M.isSheaf⟩

include hcover in
theorem onOpen_cover (U : Opens C) : U ≤ ⨆ r, U ⊓ W r := by
  intro p hp
  obtain ⟨r, hr⟩ := hcover p
  exact Opens.mem_iSup.mpr ⟨r, hp, hr⟩

include hcover in
theorem coordinates_injective (U : Opens C) : Function.Injective ((Ueda.OrdinaryGluing.LocalBasisData.coordinates B) U) := by
  intro m l h
  apply (abelianSheaf (M := M)).eq_of_locally_eq' (fun r => U ⊓ W r) U
    (fun _ => homOfLE inf_le_left) (onOpen_cover hcover U)
  intro r
  apply (B.equiv r (U ⊓ W r) inf_le_right).symm.injective
  exact congrArg (fun f : Descent.Sections C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) U => f.val r) h

theorem compatible_locals (U : Opens C) (f : Descent.Sections C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) U) :
    TopCat.Presheaf.IsCompatible (X := TopCat.of C) M.val.presheaf (fun r => U ⊓ W r)
      (fun r => B.equiv r (U ⊓ W r) inf_le_right (f.val r)) := by
  intro r s
  let Q : Opens C := (U ⊓ W r) ⊓ (U ⊓ W s)
  have hQr : Q ≤ W r := inf_le_left.trans inf_le_right
  have hQs : Q ≤ W s := inf_le_right.trans inf_le_right
  have he : ((Ueda.OrdinaryGluing.LocalBasisData.changeOn B) r s Q hQr hQs).val *
      sectionRingRestriction C (homOfLE (show Q ≤ U ⊓ W r from inf_le_left)) (f.val r) =
      sectionRingRestriction C (homOfLE (show Q ≤ U ⊓ W s from inf_le_right)) (f.val s) := by
    rw [← (Ueda.OrdinaryGluing.LocalBasisData.transitions_restrict B) r s Q hQr hQs]
    apply Subtype.ext
    funext p
    exact f.property r s p.val p.property.1 p.property.2
  exact (B.natural r inf_le_right (homOfLE (show Q ≤ U ⊓ W r from inf_le_left)) _).trans
    (((Formal.frameChange_apply (A := SectionRing C Q) (B.equiv r Q hQr) (B.equiv s Q hQs) _).symm.trans
      (congrArg (B.equiv s Q hQs) he)).trans
        (B.natural s inf_le_right (homOfLE (show Q ≤ U ⊓ W s from inf_le_right)) _).symm)

include hcover in
theorem coordinates_surjective (U : Opens C) : Function.Surjective ((Ueda.OrdinaryGluing.LocalBasisData.coordinates B) U) := by
  intro f
  let sf : ∀ r, (abelianSheaf (M := M)).obj.obj (op (U ⊓ W r)) :=
    fun r => B.equiv r (U ⊓ W r) inf_le_right (f.val r)
  have hs : TopCat.Presheaf.IsCompatible (X := TopCat.of C)
      (abelianSheaf (M := M)).obj (fun r => U ⊓ W r) sf := (Ueda.OrdinaryGluing.LocalBasisData.compatible_locals B) U f
  obtain ⟨m, hm, _⟩ := (abelianSheaf (M := M)).existsUnique_gluing' (fun r => U ⊓ W r) U
    (fun _ => homOfLE inf_le_left) (onOpen_cover hcover U)
    sf hs
  refine ⟨m, ?_⟩
  apply Subtype.ext
  funext r
  exact (congrArg (B.equiv r (U ⊓ W r) inf_le_right).symm (hm r)).trans
    ((B.equiv r (U ⊓ W r) inf_le_right).symm_apply_apply (f.val r))

def descentEquiv (U : Opens C) : M.val.obj (op U) ≃ₗ[SectionRing C U]
    Descent.Sections C W (Ueda.OrdinaryGluing.LocalBasisData.transitions B) U :=
  LinearEquiv.ofBijective ((Ueda.OrdinaryGluing.LocalBasisData.coordinates B) U) ⟨(Ueda.OrdinaryGluing.LocalBasisData.coordinates_injective B) hcover U, (Ueda.OrdinaryGluing.LocalBasisData.coordinates_surjective B) hcover U⟩

end LocalBasisData
end
end Ueda.OrdinaryGluing
