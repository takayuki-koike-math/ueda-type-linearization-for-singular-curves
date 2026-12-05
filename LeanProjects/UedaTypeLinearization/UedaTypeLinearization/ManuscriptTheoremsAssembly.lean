module

public import UedaTypeLinearization.Main.ManuscriptDiophantineTheorem

/-! Choice-free statements of manuscript Theorems 1.1 and 1.2, relative
only to the registered classical facts and approved smooth Ueda theorem. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- The choice-free manuscript condition. Every flat normal extension
gives the same condition; existence is supplied by the classical extension theorem. -/
def InfiniteTypeOfNormal (C : Set X) (hC : ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X)
    (Pic : Ordinary.PicardTheory C)
    {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (A0 : ManuscriptNormalPresentation C hC hCartier hReduced N) : Prop :=
  ∃ L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0),
    InfiniteType C hC hCartier hReduced L.val

theorem exists_normal_extension (C : Set X) (hC : ReducedAnalyticCurve C)
    (hcompact : IsCompact C) (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X) (Pic : Ordinary.PicardTheory C)
    {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (A0 : ManuscriptNormalPresentation C hC hCartier hReduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary) :
    Nonempty (Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :=
  Ordinary.exists_unitary_extension Pic hExtension hC hcompact (Ordinary.manuscriptLine A0) hflat

theorem infiniteTypeOfNormal_iff_arbitrary (C : Set X) (hC : ReducedAnalyticCurve C)
    (hCartier : Background.ReducedCurveLocalEquations X)
    (hReduced : Background.ReducedCurveGeneratorsReduced X) (Pic : Ordinary.PicardTheory C)
    {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
    (A0 : ManuscriptNormalPresentation C hC hCartier hReduced N)
    (hmax : Background.CompactReducedNormRigidity X) (hcompact : IsCompact C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    InfiniteTypeOfNormal C hC hCartier hReduced Pic A0 ↔ InfiniteType C hC hCartier hReduced L.val := by
  constructor
  · rintro ⟨M, hm⟩
    exact (infiniteType_extension_independent C hC hCartier hReduced Pic hmax hcompact
      M.val L.val (M.property.trans L.property.symm)).mp hm
  · intro h
    exact ⟨L, h⟩

theorem constructed_extension_germ_comparison
    (B : ClassicalCoverFacts X) {C : Set X} (hC : ReducedAnalyticCurve C)
    {Λ : Type} (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hcontinuity : Background.CompactUnitaryCochainContinuity X)
    (hmax : Background.CompactReducedNormRigidity X) (hc : IsCompact C)
    {R : Type} (H : Flat.NeighborhoodCocycleExtension C V (recoveredCenterFraming B hC V hV T).transition R)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Nonempty (Flat.GermIso H.normalModel L.val) :=
  H.normalModel.exists_germIso L.val hcontinuity Pic hmax hC hc
    ((constructed_normal_extension_class B hC V hV T Pic N A0 H).trans L.property.symm)


theorem theorem_1_1_intrinsic
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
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
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  obtain ⟨L⟩ := exists_normal_extension C hC hcompact hExtension B.cartier B.reduced Pic A0 hflat
  have hi := infiniteTypeOfNormal_iff_arbitrary C hC B.cartier B.reduced Pic A0 hmax hcompact L
  have h := theorem_1_1 B hExtension hNoeth hmax hMontel C hC hcompact hconn Pic N A0 hflat hfinite L
  exact ⟨hi.trans h.1, hi.trans h.2.1, hi.trans h.2.2⟩


theorem theorem_1_2_intrinsic
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPicardEuclideanPresentation X)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  obtain ⟨L⟩ := exists_normal_extension C hC hcompact hExtension B.cartier B.reduced Pic A0 hflat
  have hi := infiniteTypeOfNormal_iff_arbitrary C hC B.cartier B.reduced Pic A0 hmax hcompact L
  exact hi.trans (theorem_1_2 B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal L)

end
end Ueda.Manuscript
