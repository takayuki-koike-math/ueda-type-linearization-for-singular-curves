module
public import UedaTypeLinearization.ANNS.UedaRiemann

/-!
# The theorems of Ueda-type linearization for singular curves

Paper-facing statements with the exact hypotheses of the previously published
endpoints at 93f9337745c16a3e8a3b735a3163d0e5160443fc. Their proofs are the shared
original manuscript proofs distributed with the pinned ANNS dependency.
See Verification/Audit.lean for comparisons of the full types and axiom checks.
-/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Manuscript Ueda.Geometry

namespace UedaSupplement
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- Theorem 1.1 of the accompanying paper. -/
theorem theorem_1_1
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns
    C hC hcompact hconn N A0 hflat hfinite

/-- Theorem 1.1 for a chosen unitary flat extension. -/
theorem theorem_1_1_arbitrary
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0))
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns
    C hC hcompact hconn N A0 hflat hfinite L

/-- Theorem 1.2 of the accompanying paper. -/
theorem theorem_1_2
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  Ueda.Manuscript.theorem_1_2_riemann_from_anns
    C hC hcompact N A0 hflat d hD hconn hlocal

/-- Theorem 1.2 for a chosen unitary flat extension. -/
theorem theorem_1_2_arbitrary
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns
    C hC hcompact N A0 hflat d hD hconn hlocal L

end
end UedaSupplement
