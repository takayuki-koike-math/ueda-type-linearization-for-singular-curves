module

public import UedaTypeLinearization.PreparedGeometricAssembly
public import UedaTypeLinearization.CoverConstruction.PrescribedClassRefinement

/-! Original prescribed flat frames feed the complete prepared models.
Torsion is imposed on the original normal class; Diophantine bounds use
an original prescribed Euclidean metric and are transported to the
constructed cover. The same-frame finite-order condition is retained. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- The original prescribed datum, including locally constant functions
on full ambient overlaps. No connected-overlap condition is imposed. -/
structure FlatFraming (C : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a))) where
  transition : Flat.Cocycle V
  frame : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (transition.toComplex V a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1

namespace FlatFraming
variable {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a))}
  (F : FlatFraming C V hV frames)

def scalar : Λ → Λ → X → ℂ := F.transition.toComplex V

theorem unit (a b : Λ) (x : X) (_hx : x ∈ V a ∩ V b) : ‖F.scalar a b x‖ = 1 :=
  F.transition.toComplex_unit V a b x

def normalClass : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a) :=
  Flat.classOf _ ((F.transition.onCenter V C)⁻¹)

/-- Holomorphic tensor-power triviality in actual local coefficients is
equivalent to finite order of the prescribed flat normal class. -/
theorem normal_torsion_iff_holomorphic (m : ℕ)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hcover : C ⊆ ⋃ a, V a) :
    F.normalClass ^ m = 1 ↔
      Nonempty (Flat.HolomorphicTrivialization C V ((F.transition.onCenter V C)⁻¹ ^ m)) := by
  change (Flat.classOf _ ((F.transition.onCenter V C)⁻¹)) ^ m = 1 ↔ _
  rw [← map_pow]
  exact Flat.class_eq_one_iff_holomorphic_trivialization _ hmax hC hcompact hV hcover

end FlatFraming
end Conormal

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)

theorem original_torsion_on_cover (m : ℕ) (ht : F.normalClass ^ m = 1) :
    Flat.classOf _ (G.cover.flatCocycle F.scalar F.unit
      (G.cover.lawOfAmbientCocycle F.transition)) ^ m = 1 := by
  apply (G.cover.normal_torsion_iff_conormal F.scalar F.unit
    (G.cover.lawOfAmbientCocycle F.transition) m).mp
  have h := congrArg (G.cover.originalCenterRefinement.pullClass _ _) ht
  change G.cover.originalCenterRefinement.pullClass _ _
    ((Flat.classOf _ ((F.transition.onCenter V C)⁻¹)) ^ m) =
      G.cover.originalCenterRefinement.pullClass _ _ 1 at h
  rw [map_pow, map_one, G.cover.pull_original_normal_class F.transition] at h
  exact h

variable (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

def torsionPreparedFromFraming (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    Main.PreparedCover (ℂ × ℂ) X G.cover.Index (Fin 1) :=
  G.torsionPrepared F.scalar F.frame F.unit (G.cover.lawOfAmbientCocycle F.transition)
    hNoeth hmax hC hcompact hMontel m hm (G.original_torsion_on_cover F m ht)

def torsionControlFromFraming (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Main.SmallDivisorControl P.K P.D :=
  G.cover.fixedTorsionCorrectionControl F.scalar F.unit hMontel hcompact m hm

theorem torsion_original_infiniteType_iff_linearized (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P) :=
  G.torsion_infiniteType_iff_linearized F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact hMontel m hm
    (G.original_torsion_on_cover F m ht)

/-- Quantitative data and the complete PreparedCover are produced after
the Diophantine condition is stated on the original normal class. -/
theorem diophantine_original_model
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
      P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P) := by
  obtain ⟨N, D, ⟨Q⟩⟩ := G.cover.exists_normalizedEstimateData hNormalization hCurveMetric
    hRiemannMetric hLie hUeda hC hcompact hconn hlocal
  obtain ⟨c', hc', hlower'⟩ := G.cover.diophantine_on_constructed_cover F.transition
    Q0 Q.sourceMetric hLie c alpha hc hlower
  exact ⟨N, D, Q, c', hc', hlower', G.diophantine_infiniteType_iff_linearized
    F.scalar F.frame F.unit (G.cover.lawOfAmbientCocycle F.transition)
    hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower' ha⟩

end Geometry.ConnectedFramedMixedCover
end
end Ueda
