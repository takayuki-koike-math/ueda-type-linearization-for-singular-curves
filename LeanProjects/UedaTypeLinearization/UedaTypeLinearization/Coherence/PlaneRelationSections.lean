module
public import UedaTypeLinearization.Coherence.PlaneFreeMorphism
public import UedaTypeLinearization.Coherence.FreeVectors
public import UedaTypeLinearization.Oka.PlaneRelationRepresentatives

/-! Analytic relation generators become sections of the categorical kernel. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open AnalyticSheaf Oka
variable (D : Opens (ℂ × ℂ)) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable (φ : SheafOfModules.free (R := (structureSheaf (E := ℂ × ℂ) D).over U) I ⟶ SheafOfModules.unit ((structureSheaf (E := ℂ × ℂ) D).over U))
variable {p : ℂ × ℂ} (A : PlaneRelationGenerators (freeImageFunction D U φ) p)

def relationOpen : Opens D := U ⊓ ⟨Subtype.val ⁻¹' A.domain,
  A.isOpen.preimage continuous_subtype_val⟩

def relationObject : Over U := Over.mk (homOfLE (show relationOpen D U φ A ≤ U from inf_le_left))

def relationCoefficient (l : Fin A.count) (i : I) :
    Section (E := ℂ × ℂ) D univ (relationOpen D U φ A) :=
  sectionOfAnalytic D (relationOpen D U φ A) (A.generator l i) (by
    rintro z ⟨q, hq, rfl⟩
    exact A.generator_analytic l i q.val hq.2)

def relationVector (l : Fin A.count) :
    (SheafOfModules.free (R := (structureSheaf (E := ℂ × ℂ) D).over U) I).val.obj (op (relationObject D U φ A)) :=
  freeVector ((structureSheaf (E := ℂ × ℂ) D).over U) (relationObject D U φ A) (relationCoefficient D U φ A l)

theorem relationVector_condition (l : Fin A.count) :
    φ.val.app (op (relationObject D U φ A)) (relationVector D U φ A l) = 0 := by
  apply section_ext_value (U := relationOpen D U φ A)
  intro q
  rw [freeHom_apply ((structureSheaf (E := ℂ × ℂ) D).over U), map_sum, map_zero]
  have hterm (i : I) :
      sectionValue q (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U) (relationObject D U φ A) i
        (relationVector D U φ A l) • φ.val.app (op (relationObject D U φ A))
          (freeBasisSection ((structureSheaf (E := ℂ × ℂ) D).over U) (relationObject D U φ A) i)) =
        freeImageFunction D U φ i q.val * A.generator l i q.val := by
    change sectionValue q (_ * _) = _
    rw [map_mul]
    erw [freeImageFunction_value D U φ (relationObject D U φ A) i q]
    change sectionValue q (freeCoordinate ((structureSheaf (E := ℂ × ℂ) D).over U)
      (relationObject D U φ A) i
      (freeVector ((structureSheaf (E := ℂ × ℂ) D).over U) (relationObject D U φ A)
        (relationCoefficient D U φ A l))) * _ = _
    rw [freeCoordinate_vector]
    change A.generator l i q.val * _ = _
    exact mul_comm _ _
  simpa only [hterm] using A.relation l q.val q.property.2

def relationKernelSection (l : Fin A.count) :
    (kernel φ).val.obj (op (relationObject D U φ A)) :=
  (exists_kernelSection φ _ (relationVector D U φ A l)
    (relationVector_condition D U φ A l)).choose

theorem relationKernelSection_inclusion (l : Fin A.count) :
    kernelInclusion φ _ (relationKernelSection D U φ A l) = relationVector D U φ A l :=
  (exists_kernelSection φ _ (relationVector D U φ A l)
    (relationVector_condition D U φ A l)).choose_spec

end
end Ueda.SiteSections
