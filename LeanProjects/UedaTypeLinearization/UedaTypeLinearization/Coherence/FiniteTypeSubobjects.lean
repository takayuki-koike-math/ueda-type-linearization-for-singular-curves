module
public import UedaTypeLinearization.Coherence.PlaneStructureCoherence
public import UedaTypeLinearization.Coherence.OpenGeneration

/-! Finite-type subsheaves of coherent sheaves are coherent, using actual kernels. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem site_isFiniteType_of_iso {C : Type} [Category C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat]
    [HasBinaryProducts C]
    {R : Sheaf J RingCat} {M N : SheafOfModules R}
    (e : M ≅ N) (h : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := h.exists_localGeneratorsData
  let τ : N.LocalGeneratorsData := {
    I := σ.I, X := σ.X, coversTop := σ.coversTop,
    generators := fun i => (σ.generators i).ofEpi
      ((SheafOfModules.overFunctor R (σ.X i)).mapIso e).hom }
  refine ⟨⟨τ, { isFiniteType := ?_ }⟩⟩
  intro i
  letI := hσ.isFiniteType i
  change ((σ.generators i).ofEpi _).IsFiniteType
  infer_instance

end
end Ueda.SiteSections

namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem coherent_of_mono {Y : Type} [TopologicalSpace Y]
    (R : TopCat.Sheaf RingCat (TopCat.of Y)) {M N : SheafOfModules R}
    (i : M ⟶ N) [Mono i] (hM : M.IsFiniteType) (hN : Coherent R N) : Coherent R M := by
  refine ⟨hM, ?_⟩
  intro U n φ
  let F := SheafOfModules.overFunctor R U
  haveI : Mono ((SheafOfModules.forget (R.over U)).map (F.map i)) := by
    apply PresheafOfModules.mono_of_injective
    intro V
    haveI : Mono ((SheafOfModules.forget R).map i) := inferInstance
    exact PresheafOfModules.injective_of_mono ((SheafOfModules.forget R).map i)
      (X := op V.unop.left)
  haveI : Mono (F.map i) := (SheafOfModules.forget (R.over U)).mono_of_mono_map inferInstance
  exact SiteSections.site_isFiniteType_of_iso (kernelCompMono φ (F.map i))
    (hN.2 U n (φ ≫ F.map i))

theorem plane_ideal_coherent_of_finiteType (D : Opens (ℂ × ℂ)) (Z : Set D)
    (h : (idealSheaf (E := ℂ × ℂ) D Z).IsFiniteType) :
    Coherent (structureSheaf (E := ℂ × ℂ) D) (idealSheaf D Z) :=
  coherent_of_mono _ (kernel.ι (restrictionMorphism D Z)) h (plane_structureSheaf_coherent D)

end
end Ueda.AnalyticSheaf
