module

public import UedaTypeLinearization.Formal.BundleComparison
public import UedaTypeLinearization.Formal.JetStalks
public import UedaTypeLinearization.Formal.CompletionSheaf

/-! Canonical formal Cartier/normal cocycle trivializations enter both constructed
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

theorem torsion_cartier_iff_linearized (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.LinearizedSystem P) :=
  Formal.cartierTrivialization_iff_linearized _ G.cover.center_has_empty_interior hmax hC (fun _ => trivial)
    (G.torsionControlFromFraming F hNoeth hmax hC hcompact hMontel m hm ht)

theorem torsion_cartier_iff_infiniteType (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType :=
  Formal.cartierTrivialization_iff_infiniteType _ G.cover.center_has_empty_interior hmax hC (fun _ => trivial)
    (G.torsionControlFromFraming F hNoeth hmax hC hcompact hMontel m hm ht)

theorem torsion_cartier_iff_properMap (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m) :=
  (G.torsion_cartier_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht).trans
    (G.torsion_infiniteType_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem torsion_cartier_iff_rootAtlas (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.HasFiniteRootAtlas m :=
  (G.torsion_cartier_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht).trans
    (G.torsion_infiniteType_iff_rootAtlas F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem diophantine_original_cartier_model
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
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.LinearizedSystem P)) := by
  obtain ⟨N, D, Q, c', hc', hlower', hiff⟩ :=
    G.diophantine_original_model F hNoeth hmax hC hcompact hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower
  refine ⟨N, D, Q, c', hc', hlower', ?_⟩
  let P := G.diophantinePrepared F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hformal : Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType := by
    constructor
    · intro H
      exact Formal.infiniteType_of_formal P ((Formal.unnormalized_iff_normalized P G.cover.center_has_empty_interior hmax hC).mp ((Formal.cartierTrivialization_iff_unnormalized P G.cover.center_has_empty_interior).mp H)) (fun _ => trivial)
    · intro H
      obtain ⟨L⟩ := hiff.mp H
      exact (Formal.cartierTrivialization_iff_unnormalized P G.cover.center_has_empty_interior).mpr (Formal.unnormalized_of_normalized P (Formal.formal_of_linearized L G.cover.center_has_empty_interior))
  exact ⟨hformal, hformal.trans hiff⟩

end Geometry.ConnectedFramedMixedCover

namespace Geometry
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_geometric_torsion_cartier_equivalences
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
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.LinearizedSystem P)) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.HasFiniteRootAtlas m) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact V hV hcover frames
  exact ⟨s, A, G,
    G.torsion_cartier_iff_infiniteType F hNoeth hmax hC hcompact hMontel m hm ht,
    G.torsion_cartier_iff_linearized F hNoeth hmax hC hcompact hMontel m hm ht,
    G.torsion_cartier_iff_rootAtlas F hNoeth hmax hC hcompact hMontel m hm ht hne,
    G.torsion_cartier_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne⟩

end Geometry
end
end Ueda

