module
public import UedaTypeLinearization.Oka.SheafGenerationConverse

/-! Finite free module sheaves have actual finite coordinate vectors of
sections. The decomposition is derived from the coproduct universal
property, rather than postulated as a model of the free sheaf. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable (R : Sheaf J RingCat)
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev res {R : Sheaf J RingCat} (M : SheafOfModules R) {U V : C} (h : V ⟶ U)
    (s : M.val.obj (op U)) : M.val.obj (op V) := M.val.map h.op s

def freeProjection (i : I) : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
  Sigma.desc (fun j => if j = i then 𝟙 _ else 0)

@[simp] theorem free_inclusion_projection (i j : I) :
    SheafOfModules.ιFree j ≫ freeProjection R i = if j = i then 𝟙 _ else 0 := by
  exact Sigma.ι_desc (fun j => if j = i then 𝟙 _ else 0) j

theorem free_sum_identity :
    (∑ i : I, freeProjection R i ≫ SheafOfModules.ιFree i) =
      𝟙 (SheafOfModules.free (R := R) I) := by
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
  intro j
  change SheafOfModules.ιFree j ≫ (∑ i, freeProjection R i ≫ SheafOfModules.ιFree i) =
    SheafOfModules.ιFree j ≫ 𝟙 _
  rw [Preadditive.comp_sum, Category.comp_id]
  calc
    _ = ∑ i : I, (if j = i then 𝟙 _ else 0) ≫ SheafOfModules.ιFree (R := R) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, free_inclusion_projection]
    _ = SheafOfModules.ιFree j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [if_neg (Ne.symm hij), zero_comp]
      · intro h
        exact (h (Finset.mem_univ j)).elim

abbrev freeCoordinate (U : C) (i : I)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) : R.obj.obj (op U) :=
  (freeProjection R i).val.app (op U) x

def freeBasisSection (U : C) (i : I) : (SheafOfModules.free (R := R) I).val.obj (op U) :=
  (SheafOfModules.ιFree (R := R) i).val.app (op U) (1 : R.obj.obj (op U))

theorem freeSection_eq_basis (U : C) (i : I) :
    (SheafOfModules.freeSection (R := R) i).val (op U) = freeBasisSection R U i := rfl

theorem inclusion_apply (U : C) (i : I) (r : R.obj.obj (op U)) :
    (SheafOfModules.ιFree (R := R) i).val.app (op U) r =
      r • freeBasisSection R U i := by
  rw [freeBasisSection, ← map_smul]
  simp only [smul_eq_mul, mul_one]

theorem free_section_decomposition (U : C)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    x = ∑ i, freeCoordinate R U i x • freeBasisSection R U i := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  have hsum (f : I → (SheafOfModules.free (R := R) I ⟶ SheafOfModules.free (R := R) I)) :
      (∑ i, f i).val.app (op U) x = ∑ i, (f i).val.app (op U) x := by
    change (F.map (∑ i, f i)).hom x = ∑ i, (F.map (f i)).hom x
    rw [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  have he := congrArg
    (fun f : SheafOfModules.free (R := R) I ⟶ SheafOfModules.free (R := R) I =>
      f.val.app (op U) x) (free_sum_identity (I := I) R)
  rw [hsum] at he
  change (∑ i, (SheafOfModules.ιFree (R := R) i).val.app (op U)
    (freeCoordinate R U i x)) = x at he
  exact he.symm.trans (Finset.sum_congr rfl (fun i _ => inclusion_apply R U i _))

theorem freeCoordinate_basis (U : C) (i j : I) :
    freeCoordinate R U i (freeBasisSection R U j) = if j = i then 1 else 0 := by
  have h := congrArg (fun f : SheafOfModules.unit R ⟶ SheafOfModules.unit R =>
    f.val.app (op U) (1 : R.obj.obj (op U))) (free_inclusion_projection R i j)
  change freeCoordinate R U i (freeBasisSection R U j) = _ at h
  split_ifs with hij
  · simpa only [hij, if_true, SheafOfModules.id_val, PresheafOfModules.id_app,
      ModuleCat.id_apply] using h
  · have hz : (0 : SheafOfModules.unit R ⟶ SheafOfModules.unit R).val.app (op U) = 0 :=
      (SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)).map_zero _ _
    simpa [hij, hz] using h

theorem free_section_ext (U : C)
    (x y : (SheafOfModules.free (R := R) I).val.obj (op U))
    (h : ∀ i, freeCoordinate R U i x = freeCoordinate R U i y) : x = y := by
  rw [free_section_decomposition R U x, free_section_decomposition R U y]
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

theorem freeHom_apply (M : SheafOfModules R)
    (φ : SheafOfModules.free (R := R) I ⟶ M) (U : C)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    φ.val.app (op U) x =
      ∑ i, freeCoordinate R U i x • φ.val.app (op U) (freeBasisSection R U i) := by
  conv_lhs => rw [free_section_decomposition R U x]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_smul _ _ _)

theorem freeBasis_res {U V : C} (h : V ⟶ U) (i : I) :
    res (SheafOfModules.free (R := R) I) h (freeBasisSection R U i) =
      freeBasisSection R V i :=
  (SheafOfModules.freeSection (R := R) i).property h.op

theorem freeHom_basis_res (M : SheafOfModules R)
    (φ : SheafOfModules.free (R := R) I ⟶ M) {U V : C} (h : V ⟶ U) (i : I) :
    res M h (φ.val.app (op U) (freeBasisSection R U i)) =
      φ.val.app (op V) (freeBasisSection R V i) := by
  have he := congrArg (fun f => f (freeBasisSection R U i)) (φ.val.naturality h.op)
  change φ.val.app (op V) (res (SheafOfModules.free (R := R) I) h (freeBasisSection R U i)) =
    res M h (φ.val.app (op U) (freeBasisSection R U i)) at he
  rw [freeBasis_res] at he
  exact he.symm

theorem freeCoordinate_res {U V : C} (h : V ⟶ U) (i : I)
    (x : (SheafOfModules.free (R := R) I).val.obj (op U)) :
    freeCoordinate R V i (res (SheafOfModules.free (R := R) I) h x) =
      R.obj.map h.op (freeCoordinate R U i x) :=
  congrArg (fun f => f x) ((freeProjection R i).val.naturality h.op)

end
end Ueda.SiteSections
