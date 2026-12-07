module
public import UedaTypeLinearization.Background.AnalyticRestrictionSequence
public import UedaTypeLinearization.Background.AnalyticFunctionRealization
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Sectionwise realization of the analytic ideal sheaf. Evaluation
preserves kernels, so its sections are exactly holomorphic functions
vanishing on the specified subset. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev IdealSection (D : Opens X) (Z : Set D) (U : Opens D) :=
  (idealSheaf (E := E) D Z).val.obj (op U)

def idealInclusion (D : Opens X) (Z : Set D) (U : Opens D) :
    IdealSection (E := E) D Z U →ₗ[Section (E := E) D univ U] Section (E := E) D univ U :=
  ((kernel.ι (restrictionMorphism (E := E) D Z)).val.app (op U)).hom

theorem idealInclusion_vanishes (D : Opens X) (Z : Set D) (U : Opens D)
    (s : IdealSection (E := E) D Z U) : toSubset D Z U (idealInclusion D Z U s) = 0 := by
  have h := congrArg (fun f : idealSheaf (E := E) D Z ⟶ moduleSheaf D Z =>
    f.val.app (op U) s) (kernel.condition (restrictionMorphism D Z))
  exact h

theorem exists_idealSection (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) (hs : toSubset D Z U s = 0) :
    ∃ t : IdealSection (E := E) D Z U, idealInclusion D Z U t = s := by
  let F := SheafOfModules.evaluation (structureSheaf (E := E) D) (op U)
  let r := restrictionMorphism (E := E) D Z
  let e := PreservesKernel.iso F r ≪≫ ModuleCat.kernelIsoKer (F.map r)
  let v : (F.map r).hom.ker := ⟨s, hs⟩
  refine ⟨e.inv v, ?_⟩
  have he : e.hom ≫ ModuleCat.ofHom (F.map r).hom.ker.subtype = F.map (kernel.ι r) := by
    simp only [e, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hh := congrArg (fun f => f v) (show e.inv ≫ F.map (kernel.ι r) =
      ModuleCat.ofHom (F.map r).hom.ker.subtype by rw [← he]; simp)
  exact hh

theorem idealInclusion_res (D : Opens X) (Z : Set D) {U V : Opens D} (h : V ≤ U)
    (s : IdealSection (E := E) D Z U) :
    idealInclusion D Z V ((idealSheaf (E := E) D Z).val.map (homOfLE h).op s) =
      restriction D univ (homOfLE h) (idealInclusion D Z U s) := by
  have hh := congrArg (fun f => f s)
    ((kernel.ι (restrictionMorphism (E := E) D Z)).val.naturality (homOfLE h).op)
  exact hh

end
end Ueda.AnalyticSheaf
