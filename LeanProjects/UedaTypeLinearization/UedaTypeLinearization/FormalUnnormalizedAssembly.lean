module

public import UedaTypeLinearization.Formal.Normalization
public import UedaTypeLinearization.Formal.JetStalks
public import UedaTypeLinearization.Formal.CompletionSheaf

/-! Genuine coherent formal unit comparisons enter both constructed
geometric models. In the torsion model they are also equivalent to the
proper holomorphic divisor map and the finite root atlas. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)
  (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

theorem torsion_unnormalized_iff_linearized (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasUnnormalizedComparison P ↔ Nonempty (Main.LinearizedSystem P) :=
  Formal.unnormalized_iff_linearized _ G.cover.center_has_empty_interior hmax hC (fun _ => trivial)
    (G.torsionControlFromFraming F hNoeth hmax hC hcompact hMontel m hm ht)

theorem torsion_unnormalized_iff_infiniteType (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasUnnormalizedComparison P ↔ P.InfiniteType :=
  Formal.unnormalized_iff_infiniteType _ G.cover.center_has_empty_interior hmax hC (fun _ => trivial)
    (G.torsionControlFromFraming F hNoeth hmax hC hcompact hMontel m hm ht)

theorem torsion_unnormalized_iff_properMap (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasUnnormalizedComparison P ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m) :=
  (G.torsion_unnormalized_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht).trans
    (G.torsion_infiniteType_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem torsion_unnormalized_iff_rootAtlas (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasUnnormalizedComparison P ↔ P.HasFiniteRootAtlas m :=
  (G.torsion_unnormalized_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht).trans
    (G.torsion_infiniteType_iff_rootAtlas F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem diophantine_original_unnormalized_model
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
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass F.scalar F.unit
            (G.cover.lawOfAmbientCocycle F.transition)) n),
      let P := G.diophantinePrepared F.scalar F.frame F.unit
        (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.HasUnnormalizedComparison P ↔ P.InfiniteType) ∧
      (Formal.HasUnnormalizedComparison P ↔ Nonempty (Main.LinearizedSystem P)) := by
  obtain ⟨N, D, Q, c', hc', hlower', hiff⟩ :=
    G.diophantine_original_model F hNoeth hmax hC hcompact hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower
  refine ⟨N, D, Q, c', hc', hlower', ?_⟩
  let P := G.diophantinePrepared F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hformal : Formal.HasUnnormalizedComparison P ↔ P.InfiniteType := by
    constructor
    · intro H
      exact Formal.infiniteType_of_formal P ((Formal.unnormalized_iff_normalized P G.cover.center_has_empty_interior hmax hC).mp H) (fun _ => trivial)
    · intro H
      obtain ⟨L⟩ := hiff.mp H
      exact Formal.unnormalized_of_normalized P (Formal.formal_of_linearized L G.cover.center_has_empty_interior)
  exact ⟨hformal, hformal.trans hiff⟩

end Geometry.ConnectedFramedMixedCover

namespace Geometry
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_geometric_torsion_unnormalized_equivalences
    (B : ClassicalCoverFacts X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hne : C.Nonempty)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.FlatFraming C V hV frames) (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (s : Finset (Σ a : Λ, ↥(C ∩ V a)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        V hV frames (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
      (Formal.HasUnnormalizedComparison P ↔ P.InfiniteType) ∧
      (Formal.HasUnnormalizedComparison P ↔ Nonempty (Main.LinearizedSystem P)) ∧
      (Formal.HasUnnormalizedComparison P ↔ P.HasFiniteRootAtlas m) ∧
      (Formal.HasUnnormalizedComparison P ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact V hV hcover frames
  exact ⟨s, A, G,
    G.torsion_unnormalized_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht,
    G.torsion_unnormalized_iff_linearized F hNoeth hmax hC hcompact hMontel m hm ht,
    G.torsion_unnormalized_iff_rootAtlas F hNoeth hmax hC hcompact hMontel m hm ht hne,
    G.torsion_unnormalized_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne⟩

end Geometry
end
end Ueda

