module
public import UedaTypeLinearization.Coherence.SiteGeneration

/-! Pointwise generation on the slice site of an open subset. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SiteSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {Y : Type} [TopologicalSpace Y]
local notation "J" => Opens.grothendieckTopology Y

theorem over_cover_of_local {U : Opens Y} {V : Over U} (S : Sieve V)
    (h : ∀ p ∈ V.left, ∃ (W : Over U) (f : W ⟶ V), S f ∧ p ∈ W.left) :
    S ∈ (J).over U V := by
  rw [GrothendieckTopology.mem_over_iff]
  intro p hp
  obtain ⟨W, f, hf, hpW⟩ := h p hp
  refine ⟨W.left, f.left, ?_, hpW⟩
  exact ⟨W, f, 𝟙 W.left, hf, by simp⟩

theorem twice_over_cover_of_local {U : Opens Y} {V : Over U} {W : Over V}
    (S : Sieve W)
    (h : ∀ p ∈ W.left.left, ∃ (T : Over V) (f : T ⟶ W), S f ∧ p ∈ T.left.left) :
    S ∈ ((J).over U).over V W := by
  rw [GrothendieckTopology.mem_over_iff]
  apply over_cover_of_local
  intro p hp
  obtain ⟨T, f, hf, hpT⟩ := h p hp
  refine ⟨T.left, f.left, ?_, hpT⟩
  exact ⟨T, f, 𝟙 T.left, hf, by simp⟩

variable {R : TopCat.Sheaf RingCat (TopCat.of Y)} {U : Opens Y}

theorem isFiniteType_over_of_generators (M : SheafOfModules (R.over U))
    (h : ∀ p ∈ U, ∃ (V : Over U), p ∈ V.left ∧
      ∃ G : (M.over V).GeneratingSections, G.IsFiniteType) : M.IsFiniteType := by
  classical
  choose V hp G hG using fun p : U => h p p.property
  let σ : M.LocalGeneratorsData := {
    I := U
    X := V
    coversTop := by
      intro W
      apply over_cover_of_local
      intro p hpW
      let q : U := ⟨p, W.hom.le hpW⟩
      let T : Over U := Over.mk (homOfLE
        (show W.left ⊓ (V q).left ≤ U from inf_le_left.trans W.hom.le))
      refine ⟨T, Over.homMk (homOfLE inf_le_left), ?_, hpW, hp q⟩
      exact (Sieve.mem_ofObjects_iff ..).mpr
        ⟨q, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩
    generators := G }
  exact ⟨⟨σ, { isFiniteType := hG }⟩⟩

def overGeneratingSections_of_locally_span (M : SheafOfModules (R.over U))
    (V : Over U) {I : Type} (s : I → M.val.obj (op V))
    (h : ∀ (W : Over V) (t : M.val.obj (op W.left)) (p : Y), p ∈ W.left.left →
      ∃ (T : Over V) (f : T ⟶ W), p ∈ T.left.left ∧
        res M f.left t ∈ Submodule.span ((R.over U).obj.obj (op T.left))
          (Set.range (fun i => res M T.hom (s i)))) :
    (M.over V).GeneratingSections :=
  generatingSections_of_covering_span (M.over V) (fun i => sectionOver M V (s i)) (by
    intro W t
    apply twice_over_cover_of_local
    intro p hp
    obtain ⟨T, f, hpT, hspan⟩ := h W t p hp
    exact ⟨T, f, hspan, hpT⟩)

end
end Ueda.SiteSections
