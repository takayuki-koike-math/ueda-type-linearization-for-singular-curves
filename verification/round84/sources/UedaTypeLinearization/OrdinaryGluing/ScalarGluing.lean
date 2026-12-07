module

public import UedaTypeLinearization.Ordinary.OrdinaryPicardBackground
public import UedaTypeLinearization.Formal.PicardTensorClasses

/-! Ordinary scalar sections and unique gluing. These are the existing reduced
structure sheaf, not its formal completion. No analytic background is assumed. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

abbrev SectionRing (C : Set X) (U : Opens C) := Conormal.ScalarSection (E := ℂ × ℂ) C U
abbrev sectionRingRestriction (C : Set X) {U V : Opens C} (i : U ⟶ V) :=
  Conormal.scalarRestriction (E := ℂ × ℂ) C i
abbrev sectionRingPresheaf (C : Set X) := Conormal.scalarRingPresheaf (E := ℂ × ℂ) C
abbrev sectionRingSheaf (C : Set X) := Conormal.scalarRingSheaf (E := ℂ × ℂ) C
abbrev PointRing (C : Set X) (p : C) := Conormal.PointRing (E := ℂ × ℂ) C p
def unitAt {C : Set X} {U : Opens C} (u : (SectionRing C U)ˣ) (p : U) : PointRing C p.val :=
  u.val.val p

variable (C : Set X) {R : Type} (U : Opens C) (V : R → Opens C)
  (hsub : ∀ r, V r ≤ U) (hcover : ∀ p : U, ∃ r, p.val ∈ V r)

def MatchingSections (s : ∀ r, SectionRing C (V r)) : Prop :=
  ∀ r q (p : C) (hr : p ∈ V r) (hq : p ∈ V q),
    (s r).val ⟨p, hr⟩ = (s q).val ⟨p, hq⟩

include hcover in
theorem sectionRing_ext_of_cover (a b : SectionRing C U)
    (he : ∀ r, sectionRingRestriction C (homOfLE (hsub r)) a =
      sectionRingRestriction C (homOfLE (hsub r)) b) : a = b := by
  apply Subtype.ext
  funext p
  obtain ⟨r, hr⟩ := hcover p
  exact congrArg (fun s : SectionRing C (V r) => s.val ⟨p.val, hr⟩) (he r)

include hcover in
theorem existsUnique_scalar_glue (s : ∀ r, SectionRing C (V r)) (hs : MatchingSections C V s) :
    ∃! a : SectionRing C U, ∀ r, sectionRingRestriction C (homOfLE (hsub r)) a = s r := by
  have hc : U ≤ ⨆ r, V r := by
    intro p hp
    obtain ⟨r, hr⟩ := hcover ⟨p, hp⟩
    exact Opens.mem_iSup.mpr ⟨r, hr⟩
  have hm : TopCat.Presheaf.IsCompatible (X := TopCat.of C)
      (Conormal.scalarTypeSheaf (E := ℂ × ℂ) C).obj V s := by
    intro r q
    apply Subtype.ext
    funext p
    exact hs r q p.val p.property.1 p.property.2
  exact (Conormal.scalarTypeSheaf (E := ℂ × ℂ) C).existsUnique_gluing'
    V U (fun r => homOfLE (hsub r)) hc s hm

def glueSectionRing (s : ∀ r, SectionRing C (V r)) (hs : MatchingSections C V s) :
    SectionRing C U := (existsUnique_scalar_glue C U V hsub hcover s hs).exists.choose

theorem glueSectionRing_restrict (s : ∀ r, SectionRing C (V r))
    (hs : MatchingSections C V s) (r : R) :
    sectionRingRestriction C (homOfLE (hsub r))
      (glueSectionRing C U V hsub hcover s hs) = s r :=
  (existsUnique_scalar_glue C U V hsub hcover s hs).exists.choose_spec r

end
end Ueda.OrdinaryGluing
