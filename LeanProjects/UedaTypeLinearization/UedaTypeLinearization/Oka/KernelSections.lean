module
public import UedaTypeLinearization.Oka.FiniteFreeSheafSections
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Actual sectionwise kernels of module sheaf morphisms. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SheafGeneration
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {M N : SheafOfModules R} (φ : M ⟶ N)

abbrev kernelInclusion (U : Opens Y) := ((kernel.ι φ).val.app (op U)).hom

theorem kernelInclusion_injective (U : Opens Y) :
    Function.Injective (kernelInclusion φ U) := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  haveI : Mono (F.map (kernel.ι φ)) := inferInstance
  exact (ModuleCat.mono_iff_injective (F.map (kernel.ι φ))).mp inferInstance

theorem kernelInclusion_condition (U : Opens Y) (s : (kernel φ).val.obj (op U)) :
    φ.val.app (op U) (kernelInclusion φ U s) = 0 := by
  exact congrArg (fun f : kernel φ ⟶ N => f.val.app (op U) s) (kernel.condition φ)

theorem exists_kernelSection (U : Opens Y) (s : M.val.obj (op U))
    (hs : φ.val.app (op U) s = 0) :
    ∃ t : (kernel φ).val.obj (op U), kernelInclusion φ U t = s := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op U)
  let e := PreservesKernel.iso F φ ≪≫ ModuleCat.kernelIsoKer (F.map φ)
  let v : (F.map φ).hom.ker := ⟨s, hs⟩
  refine ⟨e.inv v, ?_⟩
  have he : e.hom ≫ ModuleCat.ofHom (F.map φ).hom.ker.subtype = F.map (kernel.ι φ) := by
    simp only [e, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact congrArg (fun f => f v) (show e.inv ≫ F.map (kernel.ι φ) =
    ModuleCat.ofHom (F.map φ).hom.ker.subtype by rw [← he]; simp)

theorem kernelInclusion_res {U V : Opens Y} (h : V ≤ U)
    (s : (kernel φ).val.obj (op U)) :
    kernelInclusion φ V (res (kernel φ) h s) = res M h (kernelInclusion φ U s) := by
  exact congrArg (fun f => f s) ((kernel.ι φ).val.naturality (homOfLE h).op)

end
end Ueda.SheafGeneration
