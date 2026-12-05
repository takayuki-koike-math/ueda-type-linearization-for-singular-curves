module

public import UedaTypeLinearization.CoverConstruction.CenterFlatFraming

/-! Geometric entry points starting with unitary flat frames on C only.
The neighborhood extension, auxiliary cover, quantitative model and
formal Cartier comparison are outputs. Torsion and Diophantine conditions
are imposed on the original centre class before any choices. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_torsion_model_from_center_flat_frames
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hne : C.Nonempty)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.CenterFlatFraming C V hV frames)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming (F.extendedFraming H) hNoeth hmax hC hcompact
        hMontel m hm ((F.extended_torsion_iff H m).mp ht)
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, ⟨H⟩⟩ := F.exists_extension hExtension hC hcompact hcover
  letI := hR
  obtain ⟨s, A, G, hroot, hproper, hflat⟩ := exists_geometric_torsion_manuscript_conditions B
    hNoeth hmax hMontel C hC hcompact hne H.domain H.isOpen H.covers
    (F.extendedFrames H) (F.extendedFraming H) m hm ((F.extended_torsion_iff H m).mp ht)
  exact ⟨R, hR, H, s, A, G, hroot, hproper, hflat⟩

theorem exists_diophantine_model_from_center_flat_frames
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.CenterFlatFraming C V hV frames)
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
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
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, ⟨H⟩⟩ := F.exists_extension hExtension hC hcompact hcover
  letI := hR
  obtain ⟨S⟩ := hCurveMetric C hC hcompact R H.domain H.isOpen H.covers
  obtain ⟨d, hd, hdlower⟩ := H.diophantine_transport Q0 S hLie c alpha hc hlower
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact H.domain H.isOpen H.covers (F.extendedFrames H)
  obtain ⟨N, D, Q, c', hc', hlower', hinf, hflat⟩ :=
    G.diophantine_original_defining_model (F.extendedFraming H) hNoeth hmax hC hcompact
      hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal S d alpha hd ha hdlower
  exact ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', hinf, hflat⟩

end
end Ueda.Geometry
