module
public import UedaTypeLinearization.ManuscriptParametrizationFoundationsAssembly
public import UedaTypeLinearization.Normalization.ProvedNormalization
public import UedaTypeLinearization.Normalization.CompactMaximumRigidity
public import UedaTypeLinearization.Normalization.CurveMetricConsequences
public import UedaTypeLinearization.Coherence.SurfaceCartanCore
public import UedaTypeLinearization.OrdinaryGluing.PicardConstruction

/-! Round84 manuscript endpoints. The full previous C12 contract is proved
by finite convergent branch discs and their global holomorphic gluing.
Theorem 1.1 uses Cartan B alone; Theorem 1.2 uses Cartan B and triangulation.
The manuscript conclusions, ordinary Picard model, and geometric hypotheses
are unchanged. No normalization premise or replacement input remains. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_normalization_foundations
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

theorem theorem_1_1_normalization_foundations_arbitrary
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

theorem theorem_1_2_normalization_foundations
    (B : Geometry.SurfaceCartanCore X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPicardEuclideanPresentation_of_triangulation X hTriangulation)
    d hD (Background.curveNormalizationOneDimensionalConsequences_proved X)
    (Background.compactCurveFlatMetric_of_triangulation X hTriangulation)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal

theorem theorem_1_2_normalization_foundations_arbitrary
    (B : Geometry.SurfaceCartanCore X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations_arbitrary B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPicardEuclideanPresentation_of_triangulation X hTriangulation)
    d hD (Background.curveNormalizationOneDimensionalConsequences_proved X)
    (Background.compactCurveFlatMetric_of_triangulation X hTriangulation)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal L

end
end Ueda.Manuscript

