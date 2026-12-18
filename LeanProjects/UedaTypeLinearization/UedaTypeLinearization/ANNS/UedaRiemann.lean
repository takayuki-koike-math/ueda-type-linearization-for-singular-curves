module
public import ANNS.Riemann.Triangulation
public import UedaTypeLinearization.ANNS.LocalizedEndpoints

@[expose] public section

/-! Application in the Ueda supplement. The ANNS library does not import this file. -/

open Set CategoryTheory
open scoped Topology Manifold ContDiff

theorem Ueda.Background.compactRiemannTriangulable_from_anns :
    Ueda.Background.CompactRiemannTriangulable :=
  fun Y _ _ _ _ _ => ANNS.Riemann.compact_riemann_triangulable Y

namespace Ueda.Manuscript
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_riemann_from_anns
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
  theorem_1_2_riemann
    C hC hcompact N A0 hflat d hD Background.compactRiemannTriangulable_from_anns hconn hlocal

theorem theorem_1_2_riemann_arbitrary_from_anns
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
  theorem_1_2_riemann_arbitrary
    C hC hcompact N A0 hflat d hD Background.compactRiemannTriangulable_from_anns hconn hlocal L

end
end Ueda.Manuscript
