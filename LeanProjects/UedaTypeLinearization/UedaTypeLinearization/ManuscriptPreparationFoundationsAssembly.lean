module
public import UedaTypeLinearization.ManuscriptLineBundleFoundationsAssembly
public import UedaTypeLinearization.Preparation.ReducedAnalyticFoundations
public import UedaTypeLinearization.OrdinaryGluing.PicardConstruction

/-! Round79 manuscript endpoints: preparation and actual surface-germ
factoriality are proved from C04. The five remaining standard inputs are
C04, C12, A02, A03 and A04; all Round78 conclusions are retained. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_preparation_foundations
    (B : ReducedAnalyticFoundations X)
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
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
  theorem_1_1_noetherian_foundations B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) hNormalization C hC
    hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite

theorem theorem_1_1_preparation_foundations_arbitrary
    (B : ReducedAnalyticFoundations X)
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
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
  theorem_1_1_noetherian_foundations_arbitrary B.toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) hNormalization C hC hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite L

theorem theorem_1_2_preparation_foundations
    (B : Geometry.ReducedAnalyticFoundations X)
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
    (Background.unitaryPicardEuclideanPresentation_of_lojasiewicz X hTriangulation hNormalization)
    d hD hNormalization
    (Background.compactCurveFlatMetric_of_lojasiewicz X hTriangulation hNormalization)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal

theorem theorem_1_2_preparation_foundations_arbitrary
    (B : Geometry.ReducedAnalyticFoundations X)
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
    (Background.unitaryPicardEuclideanPresentation_of_lojasiewicz X hTriangulation hNormalization)
    d hD hNormalization
    (Background.compactCurveFlatMetric_of_lojasiewicz X hTriangulation hNormalization)
    (fun S => Background.compactRiemannFlatMetric_of_lojasiewicz S.Source hTriangulation B.analytic)
    Background.flatHomExponential_proved hconn hlocal L

end
end Ueda.Manuscript
