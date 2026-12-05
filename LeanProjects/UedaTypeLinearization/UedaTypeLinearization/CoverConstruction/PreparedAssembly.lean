module

public import UedaTypeLinearization.NormalizedCechAssembly
public import UedaTypeLinearization.Main.FiniteType

/-! The complete PreparedCover on the already constructed geometric cover.
The intermediate constructor exposes its numerical solver argument; the
torsion and Diophantine constructors below discharge it from actual estimates.
No new background theorem is introduced. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}

namespace FramedMixedCover
variable (G : FramedMixedCover A)

theorem tuple_zero_iff (j : G.Index) (x : X) (hx : x ∈ G.domain j) :
    G.tuple j x = 0 ↔ x ∈ C := by
  rw [← G.zero_iff j x hx]
  constructor
  · intro h
    exact congrArg (fun v : EuclideanSpace ℂ (Fin 1) => v 0) h
  · intro h
    apply PiLp.ext
    intro i
    exact h

theorem matrixTransition_diagonal (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (hT : CenterTransitionLaw G.domain (G.matrixTransition T))
    (j : G.Index) (x : StalkOverlapPoints C G.domain j j) :
    G.matrixTransition T j j x = 1 := by
  have h := congrArg ((↑) : Circle → ℂ)
    ((G.flatCocycle T hunit hT).diagonal _ j ⟨x.val, x.property.1⟩ x.property.2.1)
  change T (G.source j) (G.source j) x = 1 at h
  ext i k
  fin_cases i
  fin_cases k
  exact h

theorem star_subset (j : G.Index) : G.mixed.shrinking.star j ⊆ C ∩ G.domain j := by
  change G.mixed.shrinking.star j ⊆ C ∩ G.mixed.domain j
  rw [← G.mixed.center_eq_inter]
  change _ ⊆ G.mixed.shrinking.actualCenter _ _ _ j
  rw [G.mixed.shrinking.actualCenter_eq]
  exact G.mixed.shrinking.star_subset_center j

theorem singular_star (j : G.Index) (hj : ¬ G.mixed.regular j) :
    G.mixed.shrinking.star j = C ∩ G.domain j := by
  cases j with
  | inl a => exact G.mixed.singular_center_eq a
  | inr a => exact False.elim (hj trivial)

theorem singular_centers_disjoint (j k : G.Index)
    (hj : ¬ G.mixed.regular j) (hk : ¬ G.mixed.regular k) (hjk : j ≠ k) :
    Disjoint (C ∩ G.domain j) (C ∩ G.domain k) := by
  cases j with
  | inr a => exact False.elim (hj trivial)
  | inl a =>
    cases k with
    | inr b => exact False.elim (hk trivial)
    | inl b =>
      exact (G.family.traced.family.disjoint_domains (fun h => hjk (congrArg Sum.inl h))).mono
        inter_subset_right inter_subset_right

end FramedMixedCover

namespace ConnectedFramedMixedCover
variable (G : ConnectedFramedMixedCover A) (T : Λ → Λ → X → ℂ)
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

/-- All geometric, local analytic and compatibility fields are constructed
on one cover. Admissible means every open subordinate domain: the proved
principal-ideal section laws already hold on all such domains. -/
def preparedWithSolver (kappa : ℕ → ℝ) (hkappa : ∀ n, 0 ≤ kappa n)
    (hsolve : ∀ n z B, 0 ≤ B →
      (G.cover.polynomialFrameSheaf T hframe hunit (n + 2)).toOverlapCoordinates.Bounded
        (fun j => C ∩ G.cover.domain j) z B →
      CechCoboundary (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.cover.domain j) (G.cover.isOpen j)) z →
      ∃ b, IsCechPrimitive (TwistedGraded.sectionSheaf C (n + 2))
        (fun j => centerOpen C (G.cover.domain j) (G.cover.isOpen j)) z b ∧
        (G.cover.polynomialFrameSheaf T hframe hunit (n + 2)).toSectionCharts.Bounded b
          (kappa n * B)) : Main.PreparedCover (ℂ × ℂ) X G.cover.Index (Fin 1) where
  Z := C
  V := G.cover.domain
  hV := G.cover.isOpen
  T := G.cover.matrixTransition T
  regular := G.cover.mixed.regular
  r := G.cover.mixed.retraction
  s := G.cover.tuple
  hs := G.cover.tuple_holomorphic
  hs0 j x hx := (G.cover.tuple_zero_iff j x hx.2).mpr hx.1
  hgen := G.cover.tuple_generates
  hnoeth x _ := hNoeth x
  hZ := hcompact
  hZcover := G.cover.covers
  hT := hT
  hTdiag := G.cover.matrixTransition_diagonal T hunit hT
  Tunit := G.cover.unitaryTransition T hunit
  hTunit := G.cover.unitaryTransition_matches T hunit
  hszero := G.cover.tuple_zero_iff
  M := G.cover.taylorBound
  R0 := G.cover.eta⁻¹
  eta := G.cover.eta
  hM := G.cover.taylorBound_pos.le
  hR0 := G.cover.radius_constant.1
  heta := G.cover.eta_pos
  hReta := G.cover.radius_constant.2
  hts := G.cover.hasType_one T hframe
  S := TwistedGraded.sectionSheaf C
  graded q _ := G.cover.coherentGradedPrincipal T hframe hT q
  frames q _ := G.cover.polynomialFrameSheaf T hframe hunit q
  parallel q _ := G.globalCoefficient_constants T hframe hunit hmax hC hcompact q
  evaluate q _ := G.cover.principalPolynomialEvaluation T hframe hunit hT q
  admissible := fun _ => True
  localLaws := G.cover.subordinateCoefficientLaws T hframe hunit hT (fun _ => True)
  star := G.cover.mixed.shrinking.star
  hsmall := G.cover.star_subset
  hcover _ _ hx := mem_iUnion.mp (G.cover.mixed.star_covers hx.1)
  hsing_star := G.cover.singular_star
  hsing_disjoint := G.cover.singular_centers_disjoint
  K := kappa
  D := fun _ => G.cover.family.traced.family.bound
  hK := hkappa
  hD _ := zero_le_one.trans G.cover.family.traced.family.one_le_bound
  hsolve := hsolve
  hExt n := G.cover.degreeExtension (n + 2)
  L n := G.cover.regularModelAt (n + 2)
  restriction n := G.cover.regularRestrictionAt T hunit (n + 2)
  ordinary n := G.cover.regularOrdinaryAt T hframe hunit (n + 2)
  coordinateMatch n := G.cover.originalPrincipalCompatibilityAt T hframe hunit hT (n + 2)

end ConnectedFramedMixedCover
end
end Ueda.Geometry
