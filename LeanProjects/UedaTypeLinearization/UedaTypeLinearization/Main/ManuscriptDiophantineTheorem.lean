module
public import UedaTypeLinearization.Main.ManuscriptTorsionTheorem

/-! The manuscript Theorem 1.2 in the ordinary unitary Picard torus,
with the original Diophantine condition and an arbitrary flat extension. -/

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

theorem theorem_1_2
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
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  obtain ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower, hmodel⟩ :=
    exists_diophantine_model_from_ordinary_picard B hExtension hNoeth hmax C hC hcompact
      Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal
  letI := hΛ
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, H, s, A, G, Nc, D, Q, c', hc', hlower', hformal, hflatOut⟩ := hmodel
  letI := hR
  let F := recoveredCenterFraming B hC V hV T
  let F' := F.extendedFraming H
  let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
    (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hn : Formal.normalLineClass P = H.normalModel.formalClass :=
    Formal.normalLineClass_of_ambient_refinement P H.domain H.isOpen H.covers H.transition
      G.cover.source G.cover.subordinate (by intro j k p; rfl)
  have hL := constructed_extension_matches_arbitrary B hC V hV T Pic N A0 hmax hcompact H L
  have hi := infiniteType_iff_prepared B.cartier B.reduced P hC L.val
    G.cover.center_has_empty_interior (hn.trans hL)
  exact hi.trans hflatOut

end
end Ueda.Manuscript
