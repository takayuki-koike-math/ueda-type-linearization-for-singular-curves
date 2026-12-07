module
public import UedaTypeLinearization.ManuscriptNeighborhoodFoundationsAssembly
public import UedaTypeLinearization.OrdinaryGluing.PicardConstruction

/-! Round78 endpoints use the constructed ordinary Picard group of the
actual O_C-line-sheaf isomorphism classes. No PicardTheory is supplied as
an external model. C13--C18 are all derived; seven standard inputs remain. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_line_bundle_foundations
    (B : CartanOkaFoundations X)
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
  theorem_1_1_neighborhood_foundations B hNormalization C hC
    hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite

theorem theorem_1_1_line_bundle_foundations_arbitrary
    (B : CartanOkaFoundations X)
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
  theorem_1_1_neighborhood_foundations_arbitrary B
    hNormalization C hC hcompact hconn (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat hfinite L

theorem theorem_1_2_line_bundle_foundations
    (B : Geometry.CartanOkaFoundations X)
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
  theorem_1_2_neighborhood_foundations B C hC hcompact (OrdinaryGluing.ordinaryPicardTheory C) N
    A0 hflat d hD hNormalization
    hTriangulation hconn hlocal

theorem theorem_1_2_line_bundle_foundations_arbitrary
    (B : Geometry.CartanOkaFoundations X)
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
  theorem_1_2_neighborhood_foundations_arbitrary B C hC
    hcompact (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat d hD hNormalization
    hTriangulation hconn
    hlocal L

end
end Ueda.Manuscript
