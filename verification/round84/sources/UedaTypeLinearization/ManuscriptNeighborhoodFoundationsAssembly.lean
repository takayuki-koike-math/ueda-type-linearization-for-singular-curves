module
public import UedaTypeLinearization.ManuscriptPicardFoundationsAssembly
public import UedaTypeLinearization.Background.TriangulatedNeighborhoodExtension

/-! Round77 manuscript endpoints: C16 is supplied by its compact-Hausdorff
proof, with no named background premise. The Round76 conclusions and the
arbitrary-flat-extension variants are unchanged; C13--C15 and C18 remain derived. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1_neighborhood_foundations
    (B : CartanOkaFoundations X)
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
  theorem_1_1_picard_foundations B (Background.surfaceFlatNeighborhoodExtension X) hNormalization C hC
    hcompact hconn Pic N A0 hflat hfinite

theorem theorem_1_1_neighborhood_foundations_arbitrary
    (B : CartanOkaFoundations X)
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
  theorem_1_1_picard_foundations_arbitrary B (Background.surfaceFlatNeighborhoodExtension X)
    hNormalization C hC hcompact hconn Pic N A0 hflat hfinite L

theorem theorem_1_2_neighborhood_foundations
    (B : Geometry.CartanOkaFoundations X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_picard_foundations B (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact Pic N
    A0 hflat d hD hNormalization
    hTriangulation hconn hlocal

theorem theorem_1_2_neighborhood_foundations_arbitrary
    (B : Geometry.CartanOkaFoundations X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hTriangulation : Background.LojasiewiczCompactCurveTriangulation)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_picard_foundations_arbitrary B (Background.surfaceFlatNeighborhoodExtension X) C hC
    hcompact Pic N A0 hflat d hD hNormalization
    hTriangulation hconn
    hlocal L

end
end Ueda.Manuscript
