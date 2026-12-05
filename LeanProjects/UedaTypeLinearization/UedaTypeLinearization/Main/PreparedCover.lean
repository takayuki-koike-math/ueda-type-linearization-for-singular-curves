module

public import UedaTypeLinearization.Main.SmallDivisors

/-!
# A transparent interface to the inherited conditional linearization theorem

Source status: NOT compiled in this session.

`PreparedCover` lists the inherited hypotheses individually. It has no
field asserting linearization, existence of corrected coefficients, an
extension of a chosen coefficient prefix, or either main theorem.
Constructing this data from an actual reduced curve is NOT done here.
In particular, this record is NOT a Lean proof of Proposition 5.1.

The old identifier `theorem38_relative` is retained verbatim. The closest
criterion in the supplied v0.2.10 manuscript is Theorem 3.6, not a claim
that the old and new theorem statements have already been fully matched.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- All non-numerical background data already required by the inherited
criterion. This is a list of explicit inputs, not a geometric existence
assertion. `K n` and `D n` refer to correction degree `n + 2`. -/
public structure PreparedCover (E X J ι : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι] where
  Z : Set X
  V : J → Set X
  hV : ∀ j, IsOpen (V j)
  T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ
  regular : J → Prop
  r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j)
  s : J → X → EuclideanSpace ℂ ι
  hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (V j)
  hs0 : ∀ j x, x ∈ Z ∩ V j → s j x = 0
  hgen : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
    Ideal.span (Set.range (manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p
  hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X))
  hZ : IsCompact Z
  hZcover : Z ⊆ ⋃ j, V j
  hT : CenterTransitionLaw V T
  hTdiag : ∀ (j : J) (p : StalkOverlapPoints Z V j j), T j j p = 1
  Tunit : J → J → X → Matrix.unitaryGroup ι ℂ
  hTunit : ∀ j k (p : StalkOverlapPoints Z V j k), (Tunit j k (p : X)).val = T j k p
  hszero : ∀ j x, x ∈ V j → (s j x = 0 ↔ x ∈ Z)
  M : ℝ
  R0 : ℝ
  eta : ℝ
  hM : 0 ≤ M
  hR0 : 0 < R0
  heta : 0 < eta
  hReta : Real.sqrt (Fintype.card ι : ℝ) / eta ≤ R0
  hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1
    (sectionPolynomialSystem Z V hV T s hs)
  S : ℕ → SectionSheaf ↥Z
  graded : ∀ q, 2 ≤ q →
    CoherentGradedPrincipal (I := 𝓘(ℂ, E)) V hV T hT (S q) q
  frames : ∀ q, 2 ≤ q → PolynomialFrameSheaf 𝓘(ℂ, E) Z V hV (S q) Tunit q
  parallel : ∀ q (hq : 2 ≤ q),
    GlobalParallelSectionConstants 𝓘(ℂ, E) V hV (S q) q (frames q hq)
  evaluate : ∀ q (hq : 2 ≤ q),
    PrincipalPolynomialEvaluation 𝓘(ℂ, E) V hV T (S q) q
      (frames q hq).toSectionCharts (graded q hq)
      (sectionPolynomialSystem Z V hV T s hs)
      (sectionPolynomialSystem_inIdeal Z V hV T s hs hs0)
  admissible : Set X → Prop
  localLaws : ClassicalSubordinateCoefficientLaws 𝓘(ℂ, E) Z V hV T hT S graded
    Tunit frames (sectionPolynomialSystem Z V hV T s hs)
    (sectionPolynomialSystem_inIdeal Z V hV T s hs hs0) admissible
  star : J → Set X
  hsmall : ∀ j, star j ⊆ Z ∩ V j
  hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k
  hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j
  hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
    Disjoint (Z ∩ V j) (Z ∩ V k)
  K : ℕ → ℝ
  D : ℕ → ℝ
  hK : ∀ n, 0 ≤ K n
  hD : ∀ n, 0 ≤ D n
  hsolve : ∀ n g B, 0 ≤ B →
    (frames (n + 2) (by omega)).toOverlapCoordinates.Bounded (fun j => Z ∩ V j) g B →
    CechCoboundary (S (n + 2)) (fun j => centerOpen Z (V j) (hV j)) g →
    ∃ b, IsCechPrimitive (S (n + 2)) (fun j => centerOpen Z (V j) (hV j)) g b ∧
      (frames (n + 2) (by omega)).toSectionCharts.Bounded b (K n * B)
  hExt : ∀ n,
    DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n)
  L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
    OriginalRegularTaylorModel.{0} (ι := ι) (n + 2)
  restriction : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
    RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k
      (sectionPolynomialSystem Z V hV T s hs)
      (L n j k z hj hzj hzk) (Tunit j k z)
  ordinary : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
    OriginalCoefficientTaylorData Z V hV T regular r
      (sectionPolynomialSystem Z V hV T s hs) j k z
      (L n j k z hj hzj hzk) (Tunit j k z)
      (restriction n j k z hj hzj hzk) M eta
  coordinateMatch : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
    OriginalPrincipalCoordinateCompatibility V hV T (graded (n + 2) (by omega))
      (frames (n + 2) (by omega)) j k z (restriction n j k z hj hzj hzk)

variable {E X J ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι]

/-- Independent higher-type representatives with the prescribed first
comparison. No coherence with a chosen nonlinear prefix is requested.
This is the inherited finite-order formulation, not a new formal scheme. -/
@[expose] public def PreparedCover.InfiniteType (P : PreparedCover E X J ι) : Prop :=
  ∀ n, Nonempty (RawHigherTypeSystem 𝓘(ℂ, E) P.V P.hV P.T P.admissible
    (sectionPolynomialSystem P.Z P.V P.hV P.T P.s P.hs) (n + 1))

/-- An actual finite-cover linearization, including ideal generation,
first-order normalization and full ambient-overlap transition equations. -/
public structure LinearizedSystem (P : PreparedCover E X J ι) where
  domain : J → Set X
  coord : J → X → EuclideanSpace ℂ ι
  transition : J → J → X → Matrix ι ι ℂ
  isOpen : ∀ j, IsOpen (domain j)
  subordinate : ∀ j, domain j ⊆ P.V j
  holomorphic : ∀ j,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (coord j) (domain j)
  covers : P.Z ⊆ ⋃ j, domain j
  zero_iff : ∀ j x, x ∈ domain j → (coord j x = 0 ↔ x ∈ P.Z)
  frame : ∀ (j : J) (p : X) (hp : p ∈ P.Z ∩ domain j),
    Ideal.span (Set.range
      (manifoldPointCoordinates (domain j) (isOpen j) (coord j) (holomorphic j) p hp.2)) =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ∧
    ∀ i, manifoldPointCoordinates (domain j) (isOpen j) (coord j) (holomorphic j) p hp.2 i -
      manifoldPointCoordinates (P.V j) (P.hV j) (P.s j) (P.hs j) p
        (subordinate j hp.2) i ∈ centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ 2
  locally_constant : ∀ j k,
    IsLocallyConstant (fun x : ↥(domain j ∩ domain k) => transition j k x)
  unitary : ∀ j k x, x ∈ domain j ∩ domain k →
    ∃ U : Matrix.unitaryGroup ι ℂ, U.val = transition j k x
  matches_center : ∀ (j k : J) (p : StalkOverlapPoints P.Z P.V j k),
    (p : X) ∈ domain j ∩ domain k → transition j k (p : X) = P.T j k p
  equation : ∀ j k x, x ∈ domain j ∩ domain k →
    (fun i => coord j x i) = (transition j k x).mulVec (fun i => coord k x i)
  diagonal : ∀ j x, x ∈ domain j → transition j j x = 1
  cocycle : ∀ j k l x, x ∈ domain j ∩ domain k ∩ domain l →
    transition j k x * transition k l x = transition j l x

/-- Direct invocation of the supplied core. Every field of the background
record is passed to the existing theorem; no replacement analytic theorem
is assumed. -/
public theorem PreparedCover.linearize (P : PreparedCover E X J ι)
    (hinfinite : P.InfiniteType) (control : SmallDivisorControl P.K P.D) :
    Nonempty (LinearizedSystem P) := by
  obtain ⟨W, u, T', hW, hWV, hu, hcov, hz, hf, hlc, hunit, hm, heq, hd, hc⟩ :=
    Ueda.theorem38_relative
      P.Z P.V P.hV P.T P.regular P.r P.s P.hs P.hs0 P.hgen P.hnoeth
      P.hZ P.hZcover P.hT P.hTdiag P.Tunit P.hTunit P.hszero
      control.e P.M P.R0 P.eta control.e_pos control.B control.alpha
      control.B_pos control.alpha_pos control.polynomial control.difference
      P.hM P.hR0 P.heta P.hReta P.hts P.S P.graded P.frames P.parallel P.evaluate
      P.admissible P.localLaws hinfinite
      P.star P.hsmall P.hcover P.hsing_star P.hsing_disjoint
      P.K P.D P.hK P.hD control.cost P.hsolve P.hExt
      P.L P.restriction P.ordinary P.coordinateMatch
  exact ⟨{
    domain := W
    coord := u
    transition := T'
    isOpen := hW
    subordinate := hWV
    holomorphic := hu
    covers := hcov
    zero_iff := hz
    frame := hf
    locally_constant := hlc
    unitary := hunit
    matches_center := hm
    equation := heq
    diagonal := hd
    cocycle := hc
  }⟩

/-- The bounded-cost case of the inherited criterion. Obtaining this cost
bound from finite monodromy is still a separate mathematical task. -/
public theorem PreparedCover.linearize_of_bounded_cost (P : PreparedCover E X J ι)
    (hinfinite : P.InfiniteType) (A : ℝ) (hA : 0 < A)
    (hcost : ∀ n, 2 * P.K n * P.D n ≤ A) :
    Nonempty (LinearizedSystem P) :=
  P.linearize hinfinite (SmallDivisorControl.ofBounded P.K P.D A hA hcost)

/-- A finite set of scalar model bounds suffices; selecting those models
from powers of the normal line bundle is not asserted here. -/
public theorem PreparedCover.linearize_of_finite_cost_models
    (P : PreparedCover E X J ι) (hinfinite : P.InfiniteType)
    {A : Type*} [Fintype A] (cost : A → ℝ) (index : ℕ → A)
    (hcost : ∀ n, 2 * P.K n * P.D n ≤ cost (index n)) :
    Nonempty (LinearizedSystem P) := by
  obtain ⟨control⟩ := smallDivisorControl_of_finite_models P.K P.D cost index hcost
  exact P.linearize hinfinite control

/-- The numerical part of Corollary 3.10 followed by the inherited
criterion. The estimate from normalization (Corollary 2.11) and the
construction of `P` from Proposition 5.1 have NOT been supplied here. -/
public theorem PreparedCover.linearize_of_diophantine
    (P : PreparedCover E X J ι) (hinfinite : P.InfiniteType)
    {G : Type*} [CommGroup G] [MetricSpace G] (g : G)
    (hinvariant : ∀ a b c : G, dist (a * c) (b * c) = dist a b)
    (c alpha K0 D0 : ℝ) (hc : 0 < c) (halpha : 0 < alpha)
    (hK0 : 0 < K0) (hD0 : 0 < D0)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (hKbound : ∀ n, P.K n ≤ K0 / powerDistance g (n + 1))
    (hDbound : ∀ n, P.D n ≤ D0) : Nonempty (LinearizedSystem P) :=
  P.linearize hinfinite
    (SmallDivisorControl.ofDiophantine P.K P.D P.hK P.hD g hinvariant
      c alpha K0 D0 hc halpha hK0 hD0 hlower hKbound hDbound)

end

end Ueda.Main
