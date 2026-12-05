module

public import UedaTypeLinearization.Ordinary.PicardFlatInjectivity

/-! The manuscript normal bundle as an ordinary Picard class; exact torsion
and actual unitary presentations feed the already constructed analytic models. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {hC : Geometry.ReducedAnalyticCurve C}
  {hCartier : Background.ReducedCurveLocalEquations X}
  {hReduced : Background.ReducedCurveGeneratorsReduced X}

def normalLine (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X) : LineSheaf C :=
  ⟨Conormal.normalModuleSheaf (E := ℂ × ℂ) C,
    Geometry.classical_normal_locally_free C hC hCartier hReduced⟩

variable {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (A : Geometry.ManuscriptNormalPresentation C hC hCartier hReduced N)

def manuscriptLine : LineSheaf C := ⟨N, Geometry.manuscriptNormal_locally_free A⟩

def manuscriptNormalClass : PicardClass C := classOf C (manuscriptLine A)

theorem manuscriptNormalClass_eq : manuscriptNormalClass A = classOf C (normalLine C hC hCartier hReduced) :=
  Quotient.sound ⟨A.normalIso⟩

namespace PicardTheory
variable (P : PicardTheory C)

theorem exists_presentation_on_line (L : LineSheaf C) (hflat : classOf C L ∈ P.unitary) :
    ∃ (R : Type) (V : R → Set X) (hV : ∀ r, IsOpen (V r)),
      Nonempty (Conormal.UnitarySheafPresentation C V hV L.val) := by
  obtain ⟨R, V, hV, M, T, he⟩ := (P.unitary_iff_presentation (classOf C L)).mp hflat
  obtain ⟨e⟩ := (class_eq_iff_iso C T.lineSheaf L).mp he
  exact ⟨R, V, hV, ⟨T.transport e⟩⟩

variable (hmax : Background.CompactReducedNormRigidity X) (hcompact : IsCompact C)

include hmax hcompact

theorem exists_torsion_normal_presentation (hflat : manuscriptNormalClass A ∈ P.unitary)
    (m : ℕ) (ht : letI := P.group; manuscriptNormalClass A ^ m = 1) :
    ∃ (R : Type) (V : R → Set X) (hV : ∀ r, IsOpen (V r))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C)),
      (Flat.classOf _ T.transition) ^ m = 1 ∧
        (letI := P.group; orderOf (Flat.classOf _ T.transition) = orderOf (manuscriptNormalClass A)) := by
  letI := P.group
  have hf : classOf C (normalLine C hC hCartier hReduced) ∈ P.unitary :=
    (manuscriptNormalClass_eq A) ▸ hflat
  obtain ⟨R, V, hV, ⟨T⟩⟩ := P.exists_presentation_on_line (normalLine C hC hCartier hReduced) hf
  have he : T.picardClass = manuscriptNormalClass A := (manuscriptNormalClass_eq A).symm
  refine ⟨R, V, hV, T, ?_, ?_⟩
  · exact (P.presentation_pow_iff hmax hC hcompact T m).mp ((congrArg (· ^ m) he).trans ht)
  · exact (P.presentation_order hmax hC hcompact T).symm.trans (congrArg orderOf he)

theorem manuscript_torsion_iff {R : Type} {V : R → Set X} {hV : ∀ r, IsOpen (V r)}
    (T : Conormal.UnitarySheafPresentation C V hV N) (m : ℕ) :
    letI := P.group
    manuscriptNormalClass A ^ m = 1 ↔ (Flat.classOf _ T.transition) ^ m = 1 := by
  letI := P.group
  exact P.presentation_pow_iff hmax hC hcompact T m

theorem manuscript_order_eq {R : Type} {V : R → Set X} {hV : ∀ r, IsOpen (V r)}
    (T : Conormal.UnitarySheafPresentation C V hV N) :
    letI := P.group
    orderOf (manuscriptNormalClass A) = orderOf (Flat.classOf _ T.transition) := by
  letI := P.group
  exact P.presentation_order hmax hC hcompact T

end PicardTheory
end
end Ueda.Ordinary
