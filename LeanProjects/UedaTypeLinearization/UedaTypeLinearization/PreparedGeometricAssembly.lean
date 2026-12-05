module

public import UedaTypeLinearization.CoverConstruction.PreparedAssembly

/-! Complete prepared-cover constructors with no solver or cost premise.
The finite-order hypothesis is still stated in the established actual
section/stalk model; its formal-completion interpretation is separate. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem Main.PreparedCover.admissibleBasis_of_all
    {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι]
    (P : Main.PreparedCover E X J ι) (h : ∀ W, P.admissible W) : P.AdmissibleBasis := by
  intro p W hW hp
  exact ⟨W, hW, h W, hp, Subset.rfl⟩

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.cover.domain (G.cover.matrixTransition T))
  (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

/-- The complete finite-order case. Its bounds come from ambient Montel,
actual bounded extensions, and the flat-class torsion gauge. -/
def torsionPrepared (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m)
    (ht : Flat.classOf _ (G.cover.flatCocycle T hunit hT) ^ m = 1) :
    Main.PreparedCover (ℂ × ℂ) X G.cover.Index (Fin 1) :=
  G.preparedWithSolver T hframe hunit hT hNoeth hmax hC hcompact
    (Main.torsionK m hm (G.cover.fixedPowerConstants T hunit hMontel hcompact m))
    (fun n => (G.cover.fixedPowerConstants_pos T hunit hMontel hcompact m
      (Main.torsionIndex m hm n)).le)
    (G.torsionCechPrimitives_from_class T hunit hT hframe hMontel hcompact m hm ht)

/-- The numerical control is constructed for the exact K and D stored in P. -/
def torsionPreparedControl (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m)
    (ht : Flat.classOf _ (G.cover.flatCocycle T hunit hT) ^ m = 1) :
    let P := G.torsionPrepared T hframe hunit hT hNoeth hmax hC hcompact hMontel m hm ht
    Main.SmallDivisorControl P.K P.D :=
  G.cover.fixedTorsionCorrectionControl T hunit hMontel hcompact m hm

theorem torsion_infiniteType_iff_linearized (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m)
    (ht : Flat.classOf _ (G.cover.flatCocycle T hunit hT) ^ m = 1) :
    let P := G.torsionPrepared T hframe hunit hT hNoeth hmax hC hcompact hMontel m hm ht
    P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P) := by
  let P := G.torsionPrepared T hframe hunit hT hNoeth hmax hC hcompact hMontel m hm ht
  exact P.infiniteType_iff_linearized (P.admissibleBasis_of_all (fun _ => trivial))
    (G.torsionPreparedControl T hframe hunit hT hNoeth hmax hC hcompact hMontel m hm ht)

variable {N : NormalizedCurve C} {D : NormalizedDiscCover N G.cover.domain}
  (Q : NormalizedEstimateData D) (hlocal : CurveLocallyIrreducible C)
  (c alpha : ℝ) (hc : 0 < c)
  (hlower : letI := Q.sourceMetric.metric
    ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤
      Main.powerDistance (G.cover.correctionClass T hunit hT) n)

/-- Q is the previously constructed normalized comparison data. No extra
estimate on the singular curve and no independent extension bound enter. -/
def diophantinePrepared : Main.PreparedCover (ℂ × ℂ) X G.cover.Index (Fin 1) := by
  letI := Q.sourceMetric.metric
  exact G.preparedWithSolver T hframe hunit hT hNoeth hmax hC hcompact
    (Main.geometricK (G.cover.correctionClass T hunit hT)
      (Main.transferConstant Q.KY Q.cMetric Q.diameterBound))
    (fun n => (Main.geometricK_pos _ _ c alpha
      (Main.transferConstant_pos Q.KY Q.cMetric Q.diameterBound Q.KY_pos
        Q.cMetric_pos Q.diameterBound_pos.le) hc hlower n).le)
    (G.cover.normalizedCechPrimitives T hunit hT hframe Q hcompact hlocal c alpha hc hlower)

def diophantinePreparedControl (ha : 0 < alpha) :
    let P := G.diophantinePrepared T hframe hunit hT hNoeth hmax hC hcompact
      Q hlocal c alpha hc hlower
    Main.SmallDivisorControl P.K P.D := by
  letI := Q.sourceMetric.metric
  exact G.cover.normalizedCorrectionControl T hunit hT Q c alpha hc ha hlower

theorem diophantine_infiniteType_iff_linearized (ha : 0 < alpha) :
    let P := G.diophantinePrepared T hframe hunit hT hNoeth hmax hC hcompact
      Q hlocal c alpha hc hlower
    P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P) := by
  let P := G.diophantinePrepared T hframe hunit hT hNoeth hmax hC hcompact
    Q hlocal c alpha hc hlower
  exact P.infiniteType_iff_linearized (P.admissibleBasis_of_all (fun _ => trivial))
    (G.diophantinePreparedControl T hframe hunit hT hNoeth hmax hC hcompact
      Q hlocal c alpha hc hlower ha)

end Geometry.ConnectedFramedMixedCover
end
end Ueda
