module
public import UedaTypeLinearization.ManuscriptCartanFoundationsAssembly
public import UedaTypeLinearization.Normalization.CompactMaximumRigidity
public import UedaTypeLinearization.Normalization.CurveMetricConsequences
public import UedaTypeLinearization.Coherence.SurfaceCartanCore
public import UedaTypeLinearization.OrdinaryGluing.PicardConstruction

/-! Round83 manuscript endpoints. Theorem 1.1 now uses Cartan B alone:
finite convergent parametrizations prove compact norm rigidity without C12.
Theorem 1.2 retains C12 and triangulation; C13/C18 use triangulation alone.
The manuscript conclusions, ordinary Picard model and geometric hypotheses
are unchanged. The full global normalization theorem is not claimed. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_parametrization_foundations
    (B : SurfaceCartanCore X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteTypeOfNormal C hC B.cartier B.reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteTypeOfNormal C hC B.cartier B.reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteTypeOfNormal C hC B.cartier B.reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_foundations
    B.toClassicalAnalyticFoundations.toClassicalLocalFoundations.toClassicalCoverFoundations
    (Background.surfaceFlatNeighborhoodExtension X) (Background.surfacePointNoetherian_unconditional X)
    Normalization.compactReducedNormRigidity_proved Background.surfaceMontel_proved
    C hC hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite

theorem theorem_1_1_parametrization_foundations_arbitrary
    (B : SurfaceCartanCore X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0))
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_foundations_arbitrary
    B.toClassicalAnalyticFoundations.toClassicalLocalFoundations.toClassicalCoverFoundations
    (Background.surfaceFlatNeighborhoodExtension X) (Background.surfacePointNoetherian_unconditional X)
    Normalization.compactReducedNormRigidity_proved Background.surfaceMontel_proved
    C hC hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite L

theorem theorem_1_2_parametrization_foundations
    (B : Geometry.SurfaceCartanCore X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPicardEuclideanPresentation_of_triangulation X hTriangulation)
    d hD hNormalization
    (Background.compactCurveFlatMetric_of_triangulation X hTriangulation)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal

theorem theorem_1_2_parametrization_foundations_arbitrary
    (B : Geometry.SurfaceCartanCore X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations_arbitrary B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPicardEuclideanPresentation_of_triangulation X hTriangulation)
    d hD hNormalization
    (Background.compactCurveFlatMetric_of_triangulation X hTriangulation)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal L

end
end Ueda.Manuscript

