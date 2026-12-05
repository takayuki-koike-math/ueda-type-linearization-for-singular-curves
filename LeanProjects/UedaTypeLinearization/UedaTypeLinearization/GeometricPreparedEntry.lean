module

public import UedaTypeLinearization.GeometricClassAssembly

/-! From a compact reduced curve and its original prescribed flat frames
to complete PreparedCover models. All cover data are existential outputs.
The remaining finite-order condition is explicitly the section/stalk one,
not yet an assertion about an unimplemented formal-completion sheaf. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- A convenience package of the eight already registered ordinary
geometric premises. There is no existence axiom for this record. -/
structure ClassicalCoverFacts (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop where
  stein : Background.PolydiscSteinExtension
  preparation : Background.PlaneWeierstrassPreparation
  simpleFibres : Background.ReducedWeierstrassSimpleFibres
  analytic : Background.PlaneHolomorphicAnalytic
  cartier : Background.ReducedCurveLocalEquations X
  reduced : Background.ReducedCurveGeneratorsReduced X
  singularLocus : Background.ReducedCurveSingularLocus X
  jacobian : Background.RegularCurveGeneratorDerivative X

theorem exists_geometric_torsion_model
    (B : ClassicalCoverFacts X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.FlatFraming C V hV frames) (m : ℕ) (hm : 0 < m)
    (ht : F.normalClass ^ m = 1) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (s : Finset (Σ a : Λ, ↥(C ∩ V a)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        V hV frames (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
      P.Z = C ∧ P.V = G.cover.domain ∧ P.s = G.cover.tuple ∧
        (P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P)) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact V hV hcover frames
  exact ⟨s, A, G, rfl, rfl, rfl,
    G.torsion_original_infiniteType_iff_linearized F hNoeth hmax hC hcompact hMontel m hm ht⟩

theorem exists_geometric_diophantine_model
    (B : ClassicalCoverFacts X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hLie : Background.FlatHomExponential)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.FlatFraming C V hV frames)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (s : Finset (Σ a : Λ, ↥(C ∩ V a)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        V hV frames (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A)
      (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass F.scalar F.unit
            (G.cover.lawOfAmbientCocycle F.transition)) n),
      let P := G.diophantinePrepared F.scalar F.frame F.unit
        (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      P.Z = C ∧ P.V = G.cover.domain ∧ P.s = G.cover.tuple ∧
        (P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P)) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact V hV hcover frames
  obtain ⟨N, D, Q, c', hc', hlower', hiff⟩ := G.diophantine_original_model
    F hNoeth hmax hC hcompact hNormalization hCurveMetric hRiemannMetric hLie hUeda
    hconn hlocal Q0 c alpha hc ha hlower
  exact ⟨s, A, G, N, D, Q, c', hc', hlower', rfl, rfl, rfl, hiff⟩

end
end Ueda.Geometry
