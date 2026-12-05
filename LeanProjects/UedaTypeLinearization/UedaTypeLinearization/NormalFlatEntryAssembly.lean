module

public import UedaTypeLinearization.CoverConstruction.NormalFlatClassEquivalence

/-! From the actual normal sheaf: recover conormal data, estimates and both Picard criteria. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
theorem exists_torsion_picard_model_from_normal_sheaf
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hne : C.Nonempty)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (T : Conormal.UnitarySheafPresentation C V hV M)
    (e : M ≅ Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    (m : ℕ) (hm : 0 < m) (ht : (Flat.classOf _ T.transition) ^ m = 1) :
    let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
    let hd := Conormal.classical_biduality C hC B.cartier B.reduced
    let Tc := T.recoveredPresentation e hd D0
    let F := Tc.centerFraming (Iso.refl _) D0
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming (F.extendedFraming H) hNoeth hmax hC hcompact
        hMontel m hm ((F.extended_torsion_iff H m).mp ((congrArg (fun x => x ^ m) (T.recovered_normal_class e hd D0)).trans ht))
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  classical
  let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
  let hd := Conormal.classical_biduality C hC B.cartier B.reduced
  let Tc := T.recoveredPresentation e hd D0
  let F := Tc.centerFraming (Iso.refl _) D0
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, H, s, A, G, hroot, hproper, hflat⟩ :=
    exists_torsion_model_from_center_flat_frames B hExtension hNoeth hmax hMontel
      C hC hcompact hne V hV Tc.covers (Tc.frames (Iso.refl _) D0) F m hm
      ((congrArg (fun x => x ^ m) (T.recovered_normal_class e hd D0)).trans ht)
  letI := hR
  refine ⟨R, hR, H, s, A, G, ?_, ?_, ?_⟩
  · exact (Formal.picardComparison_iff_cartier _ _).trans hroot
  · exact (Formal.picardComparison_iff_cartier _ _).trans hproper
  · exact (Formal.picardComparison_iff_cartier _ _).trans hflat


theorem exists_diophantine_picard_model_from_normal_sheaf
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (T : Conormal.UnitarySheafPresentation C V hV M)
    (e : M ≅ Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n) :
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
  classical
  let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
  let hd := Conormal.classical_biduality C hC B.cartier B.reduced
  let Tc := T.recoveredPresentation e hd D0
  let F := Tc.centerFraming (Iso.refl _) D0
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  have hlower0 : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n := by
    letI := Q0.metric
    intro n hn
    exact (hlower n hn).trans_eq
      (congrArg (fun x => Main.powerDistance x n) (T.recovered_normal_class e hd D0).symm)
  obtain ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', hinf, hflat⟩ :=
    exists_diophantine_model_from_center_flat_frames B hExtension hNoeth hmax
      C hC hcompact V hV Tc.covers (Tc.frames (Iso.refl _) D0) F hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower0
  letI := hR
  refine ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', ?_, ?_⟩
  · exact (Formal.picardComparison_iff_cartier _ _).trans hinf
  · exact (Formal.picardComparison_iff_cartier _ _).trans hflat

end
end Ueda.Geometry
