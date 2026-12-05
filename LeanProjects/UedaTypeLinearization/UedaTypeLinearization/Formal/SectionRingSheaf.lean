module

public import UedaTypeLinearization.FormalDescentAssembly
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The fixed-instance completion rings form the same genuine sheaf of rings. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X)

def sectionRingPresheaf : (Opens C)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (SectionRing (E := E) C U.unop)
  map i := RingCat.ofHom (sectionRingRestriction (E := E) C i.unop)
  map_id _ := by ext a n p; rfl
  map_comp _ _ := by ext a n p; rfl

def sectionRingPresheafIso : sectionRingPresheaf (E := E) C ≅ towerRingPresheaf (E := E) C :=
  NatIso.ofComponents
    (fun U => ((sectionRingEquiv (E := E) C U.unop).trans
      (completionSectionEquiv (E := E) C U.unop)).toRingCatIso)
    (by intro U V i; ext a p n; rfl)

def sectionRingSheaf : TopCat.Sheaf RingCat (TopCat.of C) :=
  ⟨sectionRingPresheaf (E := E) C,
    TopCat.Presheaf.isSheaf_of_iso (sectionRingPresheafIso (E := E) C).symm
      (completionSheaf (E := E) C).property⟩

variable {S : Type} (U : Opens C) (V : S → Opens C)
  (hsub : ∀ s, V s ≤ U) (hcover : ∀ p : U, ∃ s, p.val ∈ V s)

def glueSectionRing (s : ∀ r, SectionRing (E := E) C (V r))
    (hs : MatchingSections (E := E) C V s) : SectionRing (E := E) C U :=
  glueCompletion (E := E) C U V hsub hcover s hs

theorem glueSectionRing_restrict (s : ∀ r, SectionRing (E := E) C (V r))
    (hs : MatchingSections (E := E) C V s) (r : S) :
    sectionRingRestriction (E := E) C (homOfLE (hsub r))
      (glueSectionRing (E := E) C U V hsub hcover s hs) = s r :=
  glueCompletion_restrict (E := E) C U V hsub hcover s hs r

include hcover in
theorem sectionRing_ext_of_cover (a b : SectionRing (E := E) C U)
    (he : ∀ r, sectionRingRestriction (E := E) C (homOfLE (hsub r)) a =
      sectionRingRestriction (E := E) C (homOfLE (hsub r)) b) : a = b :=
  completion_ext_of_cover (E := E) C U V hsub hcover a b he

end
end Ueda.Formal
