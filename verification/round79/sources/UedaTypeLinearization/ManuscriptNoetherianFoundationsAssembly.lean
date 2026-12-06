module
public import UedaTypeLinearization.ManuscriptAnalyticFoundationsAssembly
public import UedaTypeLinearization.Background.SurfaceGermNoetherian
public import UedaTypeLinearization.Background.ClassicalAnalyticFoundations
public import UedaTypeLinearization.Background.CurveNormalizationStatement
public import UedaTypeLinearization.Background.ClassicalLocalFoundations

/-! C05 is derived from C02 and C04. No independent Noetherian hypothesis
remains in these four manuscript endpoints. All conclusions are retained. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_noetherian_foundations
    (B : ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hfinite : letI := Pic.group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0)) :
    letI := Pic.group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_classical_statements B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic) hNormalization C hC
    hcompact hconn Pic N A0 hflat hfinite

theorem theorem_1_1_noetherian_foundations_arbitrary
    (B : ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hfinite : letI := Pic.group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0))
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    letI := Pic.group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_classical_statements_arbitrary B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic)
    hNormalization C hC hcompact hconn Pic N A0 hflat hfinite L

theorem theorem_1_2_noetherian_foundations
    (B : Geometry.ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPicardEuclideanPresentation X)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_statements B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic) C hC hcompact Pic N
    A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_noetherian_foundations_arbitrary
    (B : Geometry.ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPicardEuclideanPresentation X)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_statements_arbitrary B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic) C hC
    hcompact Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn
    hlocal L

end
end Ueda.Manuscript
