module
public import UedaTypeLinearization.Coherence.SiteKernelSections
public import Mathlib.CategoryTheory.Sites.EpiMono

/-! Sectionwise generation on an arbitrary ringed site. -/
@[expose] public section
open Set CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Category C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
variable {R : Sheaf J RingCat} (M : SheafOfModules R)

def sectionOver (U : C) (s : M.val.obj (op U)) : (M.over U).sections :=
  PresheafOfModules.sectionsMk
    (fun V => res M V.unop.hom s)
    (by
      intro V W f
      change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) =
        M.val.map W.unop.hom.op s
      rw [← M.val.map_comp_apply]
      rw [← op_comp, Over.w])

def spanSieve {I : Type} (s : I → M.sections) (U : C)
    (t : M.val.obj (op U)) : Sieve U where
  arrows V f := res M f t ∈ Submodule.span (R.obj.obj (op V))
    (show Set (M.val.obj (op V)) from Set.range (fun i => (s i).val (op V)))
  downward_closed := by
    intro V W f hf g
    change M.val.map (g ≫ f).op t ∈ _
    rw [op_comp, M.val.map_comp_apply]
    apply Submodule.span_induction
      (p := fun x _ => M.val.map g.op x ∈ Submodule.span (R.obj.obj (op W))
        (show Set (M.val.obj (op W)) from Set.range (fun i => (s i).val (op W)))) _ _ _ _ hf
    · rintro _ ⟨i, rfl⟩
      exact ((s i).property g.op).symm ▸ Submodule.subset_span ⟨i, rfl⟩
    · simp
    · intro x y _ _ hx hy
      simpa using Submodule.add_mem _ hx hy
    · intro a x _ hx
      simpa using Submodule.smul_mem _ (R.obj.map g.op a) hx

theorem freeHom_epi_of_covering_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : C) (t : M.val.obj (op U)), spanSieve M s U t ∈ J U) :
    Epi (M.freeHomEquiv.symm s) := by
  let π := M.freeHomEquiv.symm s
  have hepi : Epi ((SheafOfModules.toSheaf R).map π) := by
    apply (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ _).mp
    constructor
    intro U t
    apply J.superset_covering _ (hs U t)
    intro V f hf
    let φ := (π.val.app (op V)).hom
    have hgen (i : I) : (s i).val (op V) ∈ LinearMap.range φ := by
      refine ⟨(SheafOfModules.freeSection (R := R) i).val (op V), ?_⟩
      exact congrArg (fun a : M.sections => a.val (op V))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection s i)
    have hspan : res M f t ∈ Submodule.span (R.obj.obj (op V))
        (show Set (M.val.obj (op V)) from Set.range (fun i => (s i).val (op V))) := hf
    exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i)) hspan
  exact (SheafOfModules.toSheaf R).epi_of_epi_map hepi

def generatingSections_of_covering_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : C) (t : M.val.obj (op U)), spanSieve M s U t ∈ J U) :
    M.GeneratingSections where
  I := I
  s := s
  epi := freeHom_epi_of_covering_span M s hs

end
end Ueda.SiteSections
