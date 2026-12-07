module
public import UedaTypeLinearization.Background.SheafLocalGeneration

/-! The converse of the project's sectionwise generation bridge: actual
local linear combinations imply the categorical epimorphism from a free
sheaf. No sheaf exactness or coherence assertion is assumed. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SheafGeneration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable (M : SheafOfModules.{0} R)

theorem freeHom_epi_of_locally_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : Opens Y) (t : M.val.obj (op U)), LocallyMem M (spanPresheaf M s) U t) :
    Epi (M.freeHomEquiv.symm s) := by
  let π := M.freeHomEquiv.symm s
  have hepi : Epi ((SheafOfModules.toSheaf R).map π) := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U t p hp
    obtain ⟨V, hVU, hpV, hspan⟩ := hs U t p hp
    let φ := (π.val.app (op V)).hom
    have hgen (i : I) : (s i).val (op V) ∈ LinearMap.range φ := by
      refine ⟨(SheafOfModules.freeSection (R := R) i).val (op V), ?_⟩
      exact congrArg (fun a : M.sections => a.val (op V))
        (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection s i)
    have hrange : res M hVU t ∈ LinearMap.range φ :=
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hgen i)) hspan
    obtain ⟨a, ha⟩ := hrange
    exact ⟨V, hVU, ⟨a, ha⟩, hpV⟩
  exact (SheafOfModules.toSheaf R).epi_of_epi_map hepi

def generatingSections_of_locally_span {I : Type} (s : I → M.sections)
    (hs : ∀ (U : Opens Y) (t : M.val.obj (op U)), LocallyMem M (spanPresheaf M s) U t) :
    M.GeneratingSections where
  I := I
  s := s
  epi := freeHom_epi_of_locally_span M s hs

theorem isFiniteType_of_open_generators
    (h : ∀ p : Y, ∃ (U : Opens Y), p ∈ U ∧
      ∃ G : (onOpen M U).GeneratingSections, G.IsFiniteType) : M.IsFiniteType := by
  classical
  choose U hp G hG using h
  let σ : M.LocalGeneratorsData := {
    I := Y
    X := U
    coversTop := by
      intro W p hpW
      refine ⟨W ⊓ U p, homOfLE inf_le_left, ?_, ⟨hpW, hp p⟩⟩
      exact (Sieve.mem_ofObjects_iff ..).mpr ⟨p, ⟨homOfLE inf_le_right⟩⟩
    generators := fun p => ((G p).map ((U p).sheafOfModulesEquivOver R).inverse
      ((U p).sheafOfModulesEquivOverInverseUnit R).symm).ofEpi
        (((U p).sheafOfModulesEquivOver R).unitIso.app (M.over (U p))).inv }
  refine ⟨⟨σ, ?_⟩⟩
  refine { isFiniteType := ?_ }
  intro p
  letI := hG p
  change (((G p).map _ _).ofEpi _).IsFiniteType
  infer_instance

end
end Ueda.SheafGeneration
