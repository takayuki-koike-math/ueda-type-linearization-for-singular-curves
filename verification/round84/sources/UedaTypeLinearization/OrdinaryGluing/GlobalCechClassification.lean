module

public import UedaTypeLinearization.OrdinaryGluing.GeneralLineClassification


/-! Cocycles on all covers, identified by gauges on common refinements, classify ordinary line sheaves. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000
set_option Elab.async false
variable {X : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X)

structure Presentation where
  Index : Type
  opens : Index → Opens C
  covers : ∀ p : C, ∃ r, p ∈ opens r
  cocycle : Cocycle C opens

namespace Presentation
variable {C} (A B : Presentation C)

def commonOpen (r : A.Index × B.Index) : Opens C := A.opens r.1 ⊓ B.opens r.2

theorem commonCover (p : C) : ∃ r, p ∈ A.commonOpen B r := by
  obtain ⟨r, hr⟩ := A.covers p
  obtain ⟨s, hs⟩ := B.covers p
  exact ⟨(r, s), hr, hs⟩

def leftRefinement : Descent.Refinement C A.opens (A.commonOpen B) where
  source := Prod.fst
  subordinate _ := inf_le_left
  covers := A.commonCover B

def rightRefinement : Descent.Refinement C B.opens (A.commonOpen B) where
  source := Prod.snd
  subordinate _ := inf_le_right
  covers := A.commonCover B

def Compatible : Prop :=
  ∃ u, Descent.GaugeEquation C (A.commonOpen B)
    ((A.leftRefinement B).pullCocycle A.cocycle).val
    ((A.rightRefinement B).pullCocycle B.cocycle).val u

def lineModel : LineSheaf C := lineSheaf C A.opens A.covers A.cocycle

theorem compatible_iff_iso : A.Compatible B ↔ Nonempty (A.lineModel.val ≅ B.lineModel.val) := by
  let a := (A.leftRefinement B).pullCocycle A.cocycle
  let b := (A.rightRefinement B).pullCocycle B.cocycle
  have h : A.Compatible B ↔ Nonempty (Descent.moduleSheaf C (A.commonOpen B) a.val ≅
      Descent.moduleSheaf C (A.commonOpen B) b.val) :=
    (Descent.sheafIso_iff_gauge C (A.commonOpen B) a.val b.val a.property b.property).symm
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨e⟩
    exact ⟨(A.leftRefinement B).sheafIso A.cocycle.val A.cocycle.property ≪≫ e ≪≫
      ((A.rightRefinement B).sheafIso B.cocycle.val B.cocycle.property).symm⟩
  · rintro ⟨e⟩
    exact ⟨((A.leftRefinement B).sheafIso A.cocycle.val A.cocycle.property).symm ≪≫ e ≪≫
      (A.rightRefinement B).sheafIso B.cocycle.val B.cocycle.property⟩

end Presentation

def presentationSetoid : Setoid (Presentation C) where
  r := Presentation.Compatible
  iseqv := {
    refl A := (A.compatible_iff_iso A).mpr ⟨Iso.refl A.lineModel.val⟩
    symm := by
      intro A B h
      obtain ⟨e⟩ := (A.compatible_iff_iso B).mp h
      exact (B.compatible_iff_iso A).mpr ⟨e.symm⟩
    trans := by
      intro A B D hAB hBD
      obtain ⟨e⟩ := (A.compatible_iff_iso B).mp hAB
      obtain ⟨f⟩ := (B.compatible_iff_iso D).mp hBD
      exact (A.compatible_iff_iso D).mpr ⟨e ≪≫ f⟩ }

abbrev GlobalClass := Quotient (presentationSetoid C)

def globalToLineClass : GlobalClass C → LineClass C :=
  Quotient.lift (fun A => Quotient.mk _ A.lineModel) (by
    intro A B h
    exact Quotient.sound ((A.compatible_iff_iso B).mp h))

theorem globalToLineClass_injective : Function.Injective (globalToLineClass C) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro A B h
  exact Quotient.sound ((A.compatible_iff_iso B).mpr (Quotient.exact h))

theorem globalToLineClass_surjective : Function.Surjective (globalToLineClass C) := by
  intro L
  obtain ⟨R, W, hc, q, hq⟩ := every_lineClass_has_cech_representative L
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (coboundaries C W) q
  refine ⟨Quotient.mk _ ⟨R, W, hc, a⟩, ?_⟩
  exact (congrArg (toLineClass C W hc) ha).trans hq

def globalClassification : GlobalClass C ≃ LineClass C :=
  Equiv.ofBijective (globalToLineClass C) ⟨globalToLineClass_injective C, globalToLineClass_surjective C⟩

end
end Ueda.OrdinaryGluing.Cech
