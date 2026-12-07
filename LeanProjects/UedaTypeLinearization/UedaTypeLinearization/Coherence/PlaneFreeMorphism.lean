module
public import UedaTypeLinearization.Coherence.PlaneSectionValues
public import UedaTypeLinearization.Coherence.SliceGeneration

/-! A morphism from a finite free structure sheaf is a tuple of actual analytic functions. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open AnalyticSheaf
variable (D : Opens (ℂ × ℂ)) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
local notation "𝒪" => structureSheaf (E := ℂ × ℂ) D

abbrev sliceTop {Y : Type} [TopologicalSpace Y] (V : Opens Y) : Over V := Over.mk (𝟙 V)

def freeImageFunction
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (i : I) : ℂ × ℂ → ℂ :=
  functionOfSection D U (φ.val.app (op (sliceTop U))
    (freeBasisSection ((𝒪).over U) (sliceTop U) i))

theorem freeImageFunction_analytic
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (i : I) : AnalyticOnNhd ℂ (freeImageFunction D U φ i) (ambientOpen D U) :=
  functionOfSection_analytic D U _

theorem freeImageFunction_value
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (W : Over U) (i : I) (p : W.left) :
    sectionValue p (φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i)) =
      freeImageFunction D U φ i p.val := by
  have he := freeHom_basis_res ((𝒪).over U) (SheafOfModules.unit ((𝒪).over U)) φ
    (Over.homMk W.hom : W ⟶ sliceTop U) i
  have h := congrArg (fun s : Section (E := ℂ × ℂ) D univ W.left => sectionValue p s) he
  change sectionValue ⟨p.val, W.hom.le p.property⟩
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i)) = _ at h
  rw [← h]
  exact (functionOfSection_value D U _ ⟨p.val, W.hom.le p.property⟩).symm

theorem freeImageFunction_relation
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (W : Over U) (x : (SheafOfModules.free (R := (𝒪).over U) I).val.obj (op W))
    (hx : φ.val.app (op W) x = 0) (p : W.left) :
    ∑ i, freeImageFunction D U φ i p.val *
      sectionValue p (freeCoordinate ((𝒪).over U) W i x) = 0 := by
  have h := congrArg (sectionValue p) (freeHom_apply ((𝒪).over U) _ φ W x)
  rw [hx, map_zero, map_sum] at h
  have he (i : I) :
      sectionValue p (freeCoordinate ((𝒪).over U) W i x •
        φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i)) =
      freeImageFunction D U φ i p.val * sectionValue p (freeCoordinate ((𝒪).over U) W i x) := by
    change sectionValue p (_ * _) = _
    rw [map_mul, freeImageFunction_value]
    exact mul_comm _ _
  simpa only [he] using h.symm

end
end Ueda.SiteSections
