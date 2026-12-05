module

public import UedaTypeLinearization.Ordinary.CartierGermTransitions

/-! The manuscript's restricted divisor bundle and the actual normal sheaf.
The reciprocal-frame atlas is the usual O_X(C)|_C construction; it is not
defined by an assumed isomorphism with the normal sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (hC : ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

abbrev ManuscriptNormalPresentation
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)) :=
  Conormal.RestrictedCartierPresentation (classicalEquationFamily C hC hCartier)
    (reduced_curve_empty_interior C hC hCartier hReduced) N

def manuscriptNormalModel :
    ManuscriptNormalPresentation C hC hCartier hReduced (Conormal.normalModuleSheaf (E := ℂ × ℂ) C) :=
  Conormal.normalCartierPresentation _ _

variable {C hC hCartier hReduced}
  {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (A : ManuscriptNormalPresentation C hC hCartier hReduced N)

include A

def manuscriptNormalIso : N ≅ Conormal.normalModuleSheaf (E := ℂ × ℂ) C := A.normalIso

theorem manuscriptNormalClass : Conormal.ordinaryClassOf C N = Conormal.normalOrdinaryClass C :=
  (Conormal.ordinaryClass_eq_iff_iso C _ _).mpr ⟨A.normalIso⟩

theorem manuscriptNormal_locally_free : Conormal.OrdinaryLocallyRankOne C N :=
  ⟨C, Conormal.equationCover (classicalEquationFamily C hC hCartier),
    Conormal.equationCover_covers _, ⟨A.basis⟩⟩

theorem manuscriptNormal_unitary_iff :
    Conormal.IsUnitaryFlatClass C (Conormal.ordinaryClassOf C N) ↔
      Conormal.IsUnitaryFlatClass C (Conormal.normalOrdinaryClass C) := by
  rw [manuscriptNormalClass A]

theorem manuscriptNormal_unitary_iff_conormal :
    Conormal.IsUnitaryFlatClass C (Conormal.ordinaryClassOf C N) ↔
      Conormal.IsUnitaryFlatClass C (Conormal.conormalOrdinaryClass C) :=
  (manuscriptNormal_unitary_iff A).trans
    (Conormal.normal_unitary_iff_conormal_unitary C hC hCartier hReduced)

def manuscriptUnitaryPresentation {Λ : Type} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
    (T : Conormal.UnitarySheafPresentation C V hV N) :
    Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C) :=
  T.transport A.normalIso

theorem manuscriptUnitaryPresentation_transition {Λ : Type} {V : Λ → Set X}
    {hV : ∀ a, IsOpen (V a)} (T : Conormal.UnitarySheafPresentation C V hV N) :
    (manuscriptUnitaryPresentation A T).transition = T.transition := rfl

end
end Ueda.Geometry
