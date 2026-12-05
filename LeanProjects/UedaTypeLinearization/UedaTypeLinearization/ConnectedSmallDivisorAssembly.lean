module

public import UedaTypeLinearization.CoverConstruction.ConnectedFramedCover
public import UedaTypeLinearization.CoverConstruction.GeometricSmallDivisors

/-! Actual connected cover and quantitative coefficient-sheaf assembly.
Connectedness is now a construction output. Quantitative descent and
growth are proved with explicit constants; smooth coercivity and geometric
metric data remain visible inputs, never additional background axioms. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}

namespace ConnectedFramedMixedCover
variable (G : ConnectedFramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.cover.domain (G.cover.matrixTransition T))
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

def classicalCoefficientCover :
    ClassicalCoefficientCover 𝓘(ℂ, ℂ × ℂ) G.cover.domain G.cover.isOpen
      (G.cover.matrixTransition T) hT
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C)
      (fun q _ => G.cover.coherentGradedPrincipal T hframe hT q)
      (sectionPolynomialSystem C G.cover.domain G.cover.isOpen
        (G.cover.matrixTransition T) G.cover.tuple G.cover.tuple_holomorphic)
      (G.cover.originalSection_inIdeal T) :=
  G.cover.classicalCoefficientCover T hframe hunit hT hmax hC hcompact
    (fun i => (G.connected i).isPreconnected)

include hframe hunit hT hmax hC hcompact in
theorem flatLeadingLifts :
    FlatLeadingLifts (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.cover.domain G.cover.isOpen
      (G.cover.matrixTransition T))
      (sectionPolynomialSystem C G.cover.domain G.cover.isOpen
        (G.cover.matrixTransition T) G.cover.tuple G.cover.tuple_holomorphic) :=
  G.cover.flatLeadingLifts T hframe hunit hT hmax hC hcompact
    (fun i => (G.connected i).isPreconnected)

include hmax hC hcompact in
theorem globalCoefficient_constants (q : ℕ) :
    GlobalParallelSectionConstants 𝓘(ℂ, ℂ × ℂ) G.cover.domain G.cover.isOpen
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) q
      (G.cover.polynomialFrameSheaf T hframe hunit q) :=
  G.cover.globalCoefficient_constants T hframe hunit hmax hC hcompact
    (fun i => (G.connected i).isPreconnected) q

end ConnectedFramedMixedCover

namespace FramedMixedCover
variable (G : FramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  {F Y L : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
  (P : HolomorphicCoverPullback (E := ℂ × ℂ) (F := F) (Y := Y) (L := L) C G.domain)
  {H : Type} [CommGroup H] [MetricSpace H]

/-- No singular Cech estimate is assumed here: it is derived by pullback
from the smooth source, with the exact same coefficient phase and norm. -/
theorem geometricFunctionEstimate (g : H) (KY cMetric R cDioph alpha : ℝ)
    (hKY : 0 ≤ KY) (hcMetric : 0 < cMetric) (hcDioph : 0 < cDioph)
    (hlower : ∀ n : ℕ, 0 < n → cDioph * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance g n)
    (dY : ℕ → ℝ)
    (hmetric : ∀ n, cMetric * Main.powerDistance g (n + 1) ≤ dY n)
    (hdiam : ∀ n, Main.powerDistance g (n + 1) ≤ R)
    (hsource : ∀ n, FunctionCechCoercive (E := F) Set.univ P.domain
      (P.transition (fun j k x => RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2)))
      (KY / dY n)) (n : ℕ) :
    FunctionCechEstimate (E := ℂ × ℂ) C G.domain
      (fun j k x => RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2))
      (Main.geometricK g (Main.transferConstant KY cMetric R) n) :=
  P.function_estimate_transfer _ (fun j k x _ _ => RankOne.phase_norm _ _) KY cMetric R
    (Main.powerDistance g (n + 1)) (dY n) hKY hcMetric
    (Main.powerDistance_pos_of_diophantine g cDioph alpha hcDioph hlower (n + 1) (by omega))
    (hmetric n) (hdiam n) (hsource n)

theorem geometricCechPrimitives (g : H) (KY cMetric R cDioph alpha : ℝ)
    (hKY : 0 ≤ KY) (hcMetric : 0 < cMetric) (hcDioph : 0 < cDioph)
    (hlower : ∀ n : ℕ, 0 < n → cDioph * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance g n)
    (dY : ℕ → ℝ)
    (hmetric : ∀ n, cMetric * Main.powerDistance g (n + 1) ≤ dY n)
    (hdiam : ∀ n, Main.powerDistance g (n + 1) ≤ R)
    (hsource : ∀ n, FunctionCechCoercive (E := F) Set.univ P.domain
      (P.transition (fun j k x => RankOne.phase (G.unitaryTransition T hunit j k x) (n + 2)))
      (KY / dY n)) (n : ℕ) :
    ∀ z B, 0 ≤ B →
      (G.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z b ∧
        (G.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (Main.geometricK g (Main.transferConstant KY cMetric R) n * B) :=
  G.boundedCechPrimitives T hframe hunit (n + 2) _
    (G.geometricFunctionEstimate T hunit P g KY cMetric R cDioph alpha
      hKY hcMetric hcDioph hlower dY hmetric hdiam hsource n)

/-- Uses the extension constant of this very cover, not an unrelated D_n. -/
def geometricCorrectionControl (g : H)
    (hinvariant : ∀ a b c : H, dist (a * c) (b * c) = dist a b)
    (KY cMetric R cDioph alpha : ℝ)
    (hKY : 0 < KY) (hcMetric : 0 < cMetric) (hR : 0 ≤ R)
    (hcDioph : 0 < cDioph) (halpha : 0 < alpha)
    (hlower : ∀ n : ℕ, 0 < n → cDioph * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance g n) :
    Main.SmallDivisorControl (Main.geometricK g (Main.transferConstant KY cMetric R))
      (fun _ => G.family.traced.family.bound) :=
  Main.geometricSmallDivisorControl g hinvariant (Main.transferConstant KY cMetric R)
    G.family.traced.family.bound cDioph alpha
    (Main.transferConstant_pos KY cMetric R hKY hcMetric hR)
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) G.family.traced.family.one_le_bound)
    hcDioph halpha hlower

/-- Finite estimates are transported in the prescribed frames by a
unitary trivialization of the m-th power. No t_jk^m=1 assumption. -/
theorem torsionCechPrimitives (m : ℕ) (hm : 0 < m)
    (u : G.Index → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (htriv : ∀ j k x, x ∈ C ∩ G.domain j → x ∈ C ∩ G.domain k →
      T (G.source j) (G.source k) x ^ m = u j / u k)
    (k : Fin m → ℝ)
    (hfinite : ∀ r : Fin m, FunctionCechEstimate (E := ℂ × ℂ) C G.domain
      (fun j k x => (T (G.source j) (G.source k) x)⁻¹ ^ r.val) (k r)) (n : ℕ) :
    ∀ z B, 0 ≤ B →
      (G.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.domain j) (G.isOpen j)) z b ∧
        (G.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (Main.torsionK m hm k n * B) := by
  apply G.boundedCechPrimitives T hframe hunit (n + 2)
  apply (torsion_function_estimate_of_trivialization C G.domain
    (fun j k x => T (G.source j) (G.source k) x) m hm u hu htriv k hfinite n).congr_transition
  intro j k x hxj hxk
  exact G.correction_scalar_weight T hunit n j k x ⟨hxj.2, hxk.2⟩

def torsionCorrectionControl (m : ℕ) (hm : 0 < m) (k : Fin m → ℝ) :
    Main.SmallDivisorControl (Main.torsionK m hm k) (fun _ => G.family.traced.family.bound) :=
  Main.torsionSmallDivisorControl m hm k G.family.traced.family.bound

end FramedMixedCover
end
end Ueda.Geometry
