module

public import UedaTypeLinearization.OrdinaryDiophantinePicardAssembly

/-! Ordinary manuscript normal-bundle hypotheses, with all analytic geometry
constructed as output. No prepared cover, coefficient solver or small-divisor
estimate is an input. LC unitary overlap functions are retained throughout. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_diophantine_model_from_ordinary_picard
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
    ∃ (Λ : Type) (_ : Fintype Λ) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
      (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
      (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
      (hlower : letI := Q0.metric
        ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n),
    let e := Iso.refl (Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
    let hd := Conormal.classical_biduality C hC B.cartier B.reduced
    let Tc := T.recoveredPresentation e hd D0
    let F := Tc.centerFraming (Iso.refl _) D0
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A)
      (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass (F.extendedFraming H).scalar
            (F.extendedFraming H).unit
            (G.cover.lawOfAmbientCocycle (F.extendedFraming H).transition)) n),
      let F' := F.extendedFraming H
      let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
        (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  obtain ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower⟩ :=
    Ordinary.exists_diophantine_normal_presentation Pic hmax hcompact hEuclidean A0 hflat d hD
  refine ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower, ?_⟩
  exact exists_diophantine_picard_model_from_normal_sheaf B hExtension hNoeth hmax
    C hC hcompact V hV _ T (Iso.refl _) hNormalization hCurveMetric hRiemannMetric hLie hUeda
    hconn hlocal Q0 c alpha hc ha hlower

end
end Ueda.Geometry
