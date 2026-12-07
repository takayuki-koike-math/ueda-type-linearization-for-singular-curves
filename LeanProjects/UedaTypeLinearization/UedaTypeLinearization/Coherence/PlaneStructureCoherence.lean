module
public import UedaTypeLinearization.Coherence.PlaneKernelGeneration

/-! Oka's first coherence theorem for the actual structure sheaf on every plane domain. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false

def unitGeneratingSections {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (SheafOfModules.unit R).GeneratingSections where
  I := PUnit
  s _ := (SheafOfModules.unitHomEquiv _).toFun (𝟙 _)
  epi := by
    let s : PUnit → (SheafOfModules.unit R).sections :=
      fun _ => (SheafOfModules.unitHomEquiv _).toFun (𝟙 _)
    have he : SheafOfModules.ιFree (R := R) PUnit.unit ≫
        (SheafOfModules.unit R).freeHomEquiv.symm s = 𝟙 (SheafOfModules.unit R) := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
      simp [s]
    exact epi_of_epi_fac he

instance unitGeneratingSections_finite {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (unitGeneratingSections R).IsFiniteType where
  finite := inferInstanceAs (Finite PUnit)

theorem unit_isFiniteType {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) : (SheafOfModules.unit R).IsFiniteType := by
  let G := unitGeneratingSections R
  refine ⟨⟨G.localGeneratorsData, ?_⟩⟩
  refine { isFiniteType := ?_ }
  intro U
  change (G.map _ _).IsFiniteType
  infer_instance

end
end Ueda.SiteSections

namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Oka I, with no external geometric or analytic theorem input. -/
theorem plane_structureSheaf_coherent (D : Opens (ℂ × ℂ)) :
    Coherent (structureSheaf (E := ℂ × ℂ) D)
      (SheafOfModules.unit (structureSheaf (E := ℂ × ℂ) D)) := by
  refine ⟨SiteSections.unit_isFiniteType _, ?_⟩
  intro U n φ
  exact SiteSections.plane_kernel_isFiniteType D U φ

end
end Ueda.AnalyticSheaf
