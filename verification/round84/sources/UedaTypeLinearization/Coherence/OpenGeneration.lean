module
public import UedaTypeLinearization.Coherence.SliceGeneration

/-! Finite generation on the ordinary open-set site. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}

theorem isFiniteType_of_generators (M : SheafOfModules R)
    (h : ∀ p : Y, ∃ (V : Opens Y), p ∈ V ∧
      ∃ G : (M.over V).GeneratingSections, G.IsFiniteType) : M.IsFiniteType := by
  classical
  choose V hp G hG using h
  let σ : M.LocalGeneratorsData := {
    I := Y
    X := V
    coversTop := by
      intro W p hpW
      exact ⟨W ⊓ V p, homOfLE inf_le_left,
        (Sieve.mem_ofObjects_iff ..).mpr ⟨p, ⟨homOfLE inf_le_right⟩⟩, hpW, hp p⟩
    generators := G }
  exact ⟨⟨σ, { isFiniteType := hG }⟩⟩

def generatingSections_over_of_locally_span (M : SheafOfModules R)
    (V : Opens Y) {I : Type} (s : I → M.val.obj (op V))
    (h : ∀ (W : Over V) (t : M.val.obj (op W.left)) (p : Y), p ∈ W.left →
      ∃ (T : Over V) (f : T ⟶ W), p ∈ T.left ∧
        res M f.left t ∈ Submodule.span (R.obj.obj (op T.left))
          (Set.range (fun i => res M T.hom (s i)))) :
    (M.over V).GeneratingSections :=
  generatingSections_of_covering_span (M.over V) (fun i => sectionOver M V (s i)) (by
    intro W t
    apply over_cover_of_local
    intro p hp
    obtain ⟨T, f, hpT, hspan⟩ := h W t p hp
    exact ⟨T, f, hspan, hpT⟩)

theorem isFiniteType_of_iso {M N : SheafOfModules R} (e : M ≅ N)
    (h : M.IsFiniteType) : N.IsFiniteType := by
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
