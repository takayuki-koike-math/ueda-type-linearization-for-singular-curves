module
public import UedaTypeLinearization.Coherence.SiteFreeSections

@[expose] public section
open Set CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable (R : Sheaf J RingCat) {I : Type} [Fintype I] [DecidableEq I]

def freeVector (U : C) (a : I → R.obj.obj (op U)) :
    (SheafOfModules.free (R := R) I).val.obj (op U) :=
  ∑ i, a i • freeBasisSection R U i

@[simp] theorem freeCoordinate_vector (U : C) (a : I → R.obj.obj (op U)) (i : I) :
    freeCoordinate R U i (freeVector R U a) = a i := by
  change (freeProjection R i).val.app (op U) (∑ j, a j • freeBasisSection R U j) = _
  simp only [map_sum, map_smul]
  change (∑ j, a j * freeCoordinate R U i (freeBasisSection R U j)) = _
  simp only [freeCoordinate_basis]
  simp

theorem freeVector_res {U V : C} (f : V ⟶ U) (a : I → R.obj.obj (op U)) :
    res (SheafOfModules.free (R := R) I) f (freeVector R U a) =
      freeVector R V (fun i => R.obj.map f.op (a i)) := by
  apply free_section_ext R V
  intro i
  rw [freeCoordinate_res, freeCoordinate_vector, freeCoordinate_vector]

end
end Ueda.SiteSections
