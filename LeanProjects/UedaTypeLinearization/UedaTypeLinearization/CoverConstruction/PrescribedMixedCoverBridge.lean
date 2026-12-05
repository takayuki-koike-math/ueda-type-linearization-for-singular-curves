module

public import UedaTypeLinearization.CoverConstruction.AuxiliaryFramedSelection
public import UedaTypeLinearization.CoverConstruction.PrescribedRefinementData

/-!
# The same mixed cover carries the same prescribed generators and first jets

Round16: NEW, UNVERIFIED. This is NOT a PreparedCover existence claim.
Auxiliary actual generators and their first-order comparison are explicit
inputs, not newly accepted background theorems. The new proofs construct
normal-coordinate charts, select them with their labels, and transport
these actual functions/germs to the already constructed mixed cover.
The singular domains, their bounded extensions and the testing radius are
not re-chosen by this bridge. Background theory is unchanged.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff Manifold BigOperators
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X J K Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

namespace PrescribedMixedCover
variable {F : FiniteSingularPatchFamily p s O}
  {U : Λ → Set X} {σ : Λ → X → ℂ} {κ : J → Λ}

/-- The auxiliary index of each final member. Singular and regular labels
are those selected before any center/width shrinking. -/
def indexMap (A : K → AuxiliaryRegularChart F U σ κ C) : J ⊕ K → Λ :=
  Sum.elim κ (fun k => (A k).index)

variable (A : K → AuxiliaryRegularChart F U σ κ C)
  (M : MixedAmbientCover F (fun k => (A k).product))

/-- Final regular domains lie in the SAME earlier coordinate domain. -/
theorem regular_domain_subset (k : K) :
    M.domain (Sum.inr k) ⊆ (A k).product.domain := by
  intro x hx
  exact (M.shrinking.regular_domain_compact_closure
    M.width M.width_pos M.width_lt k).2 (subset_closure hx)

/-- A genuine refinement of the auxiliary ambient cover. -/
theorem subordinate (hOU : ∀ j, O j ⊆ U (κ j)) (i : J ⊕ K) :
    M.domain i ⊆ U (indexMap A i) := by
  cases i with
  | inl j =>
      intro x hx
      exact hOU j (F.closure_subordinate j (subset_closure hx))
  | inr k => exact (regular_domain_subset A M k).trans (A k).subordinate

/-- No coordinate replacement occurs when restricting to the final domain. -/
theorem regular_equation (k : K) :
    EqOn (A k).product.normalCoordinate (σ (indexMap A (Sum.inr k)))
      (M.domain (Sum.inr k)) :=
  (A k).equation.mono (regular_domain_subset A M k)

/-- The original singular equation is the SAME auxiliary generator there. -/
theorem singular_equation (hsσ : ∀ j, EqOn (s j) (σ (κ j)) (O j)) (j : J) :
    EqOn (s j) (σ (indexMap A (Sum.inl j))) (M.domain (Sum.inl j)) := by
  intro x hx
  exact hsσ j (F.closure_subordinate j (subset_closure hx))

/-- A nonempty regular/singular intersection has the same auxiliary label;
this uses the retained origin, not an arbitrary flat-frame isomorphism. -/
theorem matching_indices (k : K) (j : J)
    (h : (M.center (Sum.inr k) ∩ M.center (Sum.inl j)).Nonempty) :
    indexMap A (Sum.inr k) = indexMap A (Sum.inl j) := by
  apply (A k).index_eq_of_center_intersection j
  obtain ⟨x, hxk, hxj⟩ := h
  exact ⟨x, ⟨hxk.1, regular_domain_subset A M k hxk.2⟩, hxj⟩

/-- Scalar transitions are literally 1 on regular/singular overlaps when
the auxiliary diagonal is 1. No trivialization of the entire flat bundle
is asserted: distinct auxiliary labels keep their original transitions. -/
theorem regular_singular_transition_one
    (hOU : ∀ j, O j ⊆ U (κ j))
    (T : ∀ a b, StalkOverlapPoints C U a b → Matrix (Fin 1) (Fin 1) ℂ)
    (hdiag : ∀ a q, T a a q = 1)
    (k : K) (j : J) (q : StalkOverlapPoints C M.domain (Sum.inr k) (Sum.inl j)) :
    refinedSectionStalkTransition C U M.domain (indexMap A) (subordinate A M hOU) T
      (Sum.inr k) (Sum.inl j) q = 1 := by
  have hsame : indexMap A (Sum.inr k) = indexMap A (Sum.inl j) := by
    apply matching_indices A M k j
    refine ⟨q, ?_, ?_⟩
    · rw [M.center_eq_inter]
      exact ⟨q.property.1, q.property.2.1⟩
    · rw [M.center_eq_inter]
      exact ⟨q.property.1, q.property.2.2⟩
  have hd : ∀ a b, a = b → ∀ r : StalkOverlapPoints C U a b, T a b r = 1 := by
    intro a b hab r
    subst b
    exact hdiag a r
  exact hd _ _ hsame _

/-- The unitary representatives are reindexed, with no new frame change. -/
theorem transition_unitary
    (hOU : ∀ j, O j ⊆ U (κ j))
    (T : ∀ a b, StalkOverlapPoints C U a b → Matrix (Fin 1) (Fin 1) ℂ)
    (Tu : Λ → Λ → X → Matrix.unitaryGroup (Fin 1) ℂ)
    (hTu : ∀ a b (q : StalkOverlapPoints C U a b),
      (Tu a b (q : X)).val = T a b q)
    (i l : J ⊕ K) (q : StalkOverlapPoints C M.domain i l) :
    (Tu (indexMap A i) (indexMap A l) (q : X)).val =
      refinedSectionStalkTransition C U M.domain (indexMap A) (subordinate A M hOU) T i l q :=
  hTu (indexMap A i) (indexMap A l)
    (refinedStalkPoint C U M.domain (indexMap A) (subordinate A M hOU) i l q)

/-- Torsion transitions keep exactly the same exponent; no new roots
of units or change of flat structure is introduced by refinement. -/
theorem transition_root_of_unity
    (hOU : ∀ j, O j ⊆ U (κ j))
    (T : ∀ a b, StalkOverlapPoints C U a b → Matrix (Fin 1) (Fin 1) ℂ)
    (m : ℕ) (hroot : ∀ a b q, (T a b q 0 0) ^ m = 1)
    (i l : J ⊕ K) (q : StalkOverlapPoints C M.domain i l) :
    (refinedSectionStalkTransition C U M.domain (indexMap A)
      (subordinate A M hOU) T i l q 0 0) ^ m = 1 :=
  hroot _ _ _

end PrescribedMixedCover

/-- The actual finite-dimensional tuple restricts to the final domains,
and generation/first order/locally constant cocycle are proved there.
The scalar used to construct the chart is exactly coordinate 0 of that
same tuple. This is the relevant rank-one entry for the manuscript. -/
theorem prescribed_mixedCover_generators_and_firstOrder
    {F : FiniteSingularPatchFamily p s O}
    (U : Λ → Set X) (hU : ∀ a, IsOpen (U a))
    (σ : Λ → X → EuclideanSpace ℂ (Fin 1))
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (σ a) (U a))
    (κ : J → Λ) (hOU : ∀ j, O j ⊆ U (κ j))
    (A : K → AuxiliaryRegularChart F U (fun a x => σ a x 0) κ C)
    (M : MixedAmbientCover F (fun k => (A k).product))
    (T : ∀ a b, StalkOverlapPoints C U a b → Matrix (Fin 1) (Fin 1) ℂ)
    (hT : CenterTransitionLaw U T)
    (hgen : ∀ a q (hq : q ∈ C ∩ U a),
      Ideal.span (Set.range (manifoldPointCoordinates (U a) (hU a) (σ a) (hσ a) q hq.2)) =
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q)
    (hfirst : ∀ a b (q : StalkOverlapPoints C U a b) i,
      (∑ l, holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(q : X)} : Set X) (T a b q i l) *
        manifoldPointCoordinates (U b) (hU b) (σ b) (hσ b) q q.property.2.2 l) -
        manifoldPointCoordinates (U a) (hU a) (σ a) (hσ a) q q.property.2.1 i ∈
          centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (q : X) ^ 2) :
    let ρ := PrescribedMixedCover.indexMap A
    let hsub := PrescribedMixedCover.subordinate A M hOU
    let Tf := refinedSectionStalkTransition C U M.domain ρ hsub T
    (∀ k, EqOn (A k).product.normalCoordinate (fun x => σ (ρ (Sum.inr k)) x 0)
      (M.domain (Sum.inr k))) ∧
    (∀ i q (hq : q ∈ C ∩ M.domain i),
      Ideal.span (Set.range (manifoldPointCoordinates (M.domain i) (M.domain_open i)
        (σ (ρ i)) ((hσ (ρ i)).mono (hsub i)) q hq.2)) =
          centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q) ∧
    CenterTransitionLaw M.domain Tf ∧
    HasType (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C M.domain M.domain_open Tf) 1
      (sectionPolynomialSystem C M.domain M.domain_open Tf
        (fun i => σ (ρ i)) (fun i => (hσ (ρ i)).mono (hsub i))) := by
  dsimp only
  refine ⟨PrescribedMixedCover.regular_equation A M,
    prescribed_generation_on_refinement C U M.domain hU M.domain_open
      (PrescribedMixedCover.indexMap A) (PrescribedMixedCover.subordinate A M hOU) σ hσ hgen,
    CenterTransitionLaw.refine U M.domain (PrescribedMixedCover.indexMap A)
      (PrescribedMixedCover.subordinate A M hOU) T hT, ?_⟩
  exact prescribed_type_on_refinement C U M.domain hU M.domain_open
    (PrescribedMixedCover.indexMap A) (PrescribedMixedCover.subordinate A M hOU) T σ hσ 1
    (prescribed_firstOrder_hasType C U hU T σ hσ hgen hfirst)

/-- End-to-end geometric entry. The original three background propositions
and raw local equations produce the singular family. Actual auxiliary
labels/functions are retained throughout the finite selection and the
same-cover common testing construction. Auxiliary ideal generation and
first-order data connect via the preceding theorem; they are not silently
provided by the zero-set inputs of this existence theorem. -/
theorem exists_prescribed_mixedCover_with_all_testing
    (hStein : Ueda.Background.PolydiscSteinExtension)
    (hPrep : Ueda.Background.PlaneWeierstrassPreparation)
    (hSimple : Ueda.Background.ReducedWeierstrassSimpleFibres)
    (p : J → X) (hp : Function.Injective p) (O : J → Set X)
    (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j) (s : J → X → ℂ)
    (hs : ∀ j, AnalyticOnNhd ℂ (surfaceEquationInChart (p j) (s j))
      (surfaceChartDomain (p j) (O j)))
    (hs0 : ∀ j, s j (p j) = 0)
    (hred : ∀ j, NoRepeatedAnalyticFactorAt (surfaceEquationInChart (p j) (s j)) 0)
    (C : Set X) (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ)
    (hOU : ∀ j, O j ⊆ U (κ j)) (hsσ : ∀ j, EqOn (s j) (σ (κ j)) (O j))
    (hUzero : ∀ a, ∀ y ∈ U a, σ a y = 0 ↔ y ∈ C)
    (hregular : ∀ x ∈ C \ Set.range p, Nonempty (PrescribedRegularEquation U σ x)) :
    ∃ F : CollarReadyTracedFamily p s O,
      ∃ t : Finset (AuxiliaryRegularChart F.traced.family U σ κ C),
        ∃ M : MixedAmbientCover F.traced.family (fun k : ↥t => k.val.product),
          ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.traced.family.collarWidth ∧
            ∀ (j : ↥t) (i : J ⊕ ↥t) (x : X),
              x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
              ∀ w ∈ closedBall (0 : ℂ) η,
                j.val.product.chart.symm ((j.val.product.chart x).1, w) ∈
                  M.domain (Sum.inr j) ∩ M.domain i := by
  obtain ⟨F⟩ := exists_collarReadyTracedFamily hStein hPrep hSimple p hp O hO hpO s hs hs0 hred
  obtain ⟨t, M, hη⟩ := F.exists_auxiliary_mixedCover hO hC hzero U σ κ hOU hsσ hUzero hregular
  exact ⟨F, t, M, hη⟩

end
end Ueda.Extension
