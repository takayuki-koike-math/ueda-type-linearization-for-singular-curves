module

public import UedaTypeLinearization.MinimalStrategyCore

/-!
# Actual defining germs and first-order data on an auxiliary refinement

Round16: NEW, UNVERIFIED. Reuses the existing concrete ring-cover pullback
and product-ideal power theorem. In particular pointwise first-order data
are not identified with global ideal powers by an unjustified assertion.

The auxiliary generators, their ideal-generation proof, and their prescribed
first-order transition remain EXPLICIT INPUTS. This file does not assert that
a holomorphic bundle or a reduced curve has already supplied those inputs.
-/

@[expose] public section
open Set Filter
open scoped Topology ContDiff Manifold BigOperators
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X Λ K ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- Restricting the actual section gives exactly its actual coordinate germ. -/
theorem prescribedSection_at_point
    (Z : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (T : ∀ a b, StalkOverlapPoints Z V a b → Matrix ι ι ℂ)
    (σ : Λ → X → EuclideanSpace ℂ ι)
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (σ a) (V a))
    (a : Λ) (p : X) (hp : p ∈ V a) (i : ι) :
    sectionPointRestriction 𝓘(ℂ, E) (V a) p hp
      (sectionPolynomialSystem Z V hV T σ hσ a i) =
        manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp i := by
  apply Subtype.ext
  change restrictFunctionGerm _
    ((fun x => normalEuclideanBasis.repr (σ a x) i) : Germ (𝓝ˢ (V a)) ℂ) =
    ((fun x => normalEuclideanBasis.repr (σ a x) i) : Germ (𝓝ˢ ({p} : Set X)) ℂ)
  simp only [restrictFunctionGerm_ofFun]

/-- A finite tuple of actual generators supplies the uniform finite
spanning needed to turn pointwise I^2 membership into HasType 1. -/
theorem prescribed_firstOrder_hasType
    (Z : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (T : ∀ a b, StalkOverlapPoints Z V a b → Matrix ι ι ℂ)
    (σ : Λ → X → EuclideanSpace ℂ ι)
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (σ a) (V a))
    (hgen : ∀ a p (hp : p ∈ Z ∩ V a),
      Ideal.span (Set.range (manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp.2)) =
        centerStalkIdeal 𝓘(ℂ, E) Z p)
    (hfirst : ∀ a b (p : StalkOverlapPoints Z V a b) i,
      (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p i l) *
        manifoldPointCoordinates (V b) (hV b) (σ b) (hσ b) p p.property.2.2 l) -
        manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p p.property.2.1 i ∈
          centerStalkIdeal 𝓘(ℂ, E) Z (p : X) ^ 2) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1
      (sectionPolynomialSystem Z V hV T σ hσ) := by
  intro a b i
  have hg : ∀ p : StalkOverlapPoints Z V a b,
      Ideal.span (Set.range (fun l => sectionPointRestriction 𝓘(ℂ, E) (V a)
        (p : X) p.property.2.1 (sectionPolynomialSystem Z V hV T σ hσ a l))) =
        centerStalkIdeal 𝓘(ℂ, E) Z (p : X) := by
    intro p
    have he : (fun l => sectionPointRestriction 𝓘(ℂ, E) (V a) (p : X) p.property.2.1
        (sectionPolynomialSystem Z V hV T σ hσ a l)) =
        manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p p.property.2.1 := by
      funext l
      exact prescribedSection_at_point Z V hV T σ hσ a p p.property.2.1 l
    rw [he]
    exact hgen a p ⟨p.property.1, p.property.2.1⟩
  apply (fixedSectionStalkCover_power_iff 𝓘(ℂ, E) Z V hV T
    (sectionPolynomialSystem Z V hV T σ hσ) a b hg 2 _).mpr
  intro p
  have hd : Discrepancy (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
      (sectionPolynomialSystem Z V hV T σ hσ) a b i p =
      (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p i l) *
        manifoldPointCoordinates (V b) (hV b) (σ b) (hσ b) p p.property.2.2 l) -
        manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p p.property.2.1 i := by
    -- A finite sum of point-indexed functions must be evaluated at p
    -- before rewriting its summands as the prescribed point germs.
    change ((∑ l, fun q : StalkOverlapPoints Z V a b =>
      holomorphicConstant 𝓘(ℂ, E) ({(q : X)} : Set X) (T a b q i l) *
        sectionPointRestriction 𝓘(ℂ, E) (V b) (q : X) q.property.2.2
          (sectionPolynomialSystem Z V hV T σ hσ b l)) p -
      sectionPointRestriction 𝓘(ℂ, E) (V a) (p : X) p.property.2.1
        (sectionPolynomialSystem Z V hV T σ hσ a i)) = _
    rw [Finset.sum_apply]
    change (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p i l) *
      sectionPointRestriction 𝓘(ℂ, E) (V b) (p : X) p.property.2.2
        (sectionPolynomialSystem Z V hV T σ hσ b l)) -
      sectionPointRestriction 𝓘(ℂ, E) (V a) (p : X) p.property.2.1
        (sectionPolynomialSystem Z V hV T σ hσ a i) = _
    simp only [prescribedSection_at_point]
  rw [hd]
  exact hfirst a b p i

/-- Pullback of the section is the restricted original function, not a
new representative with an unspecified first jet. -/
theorem prescribedSection_pullback_eq
    (Z : Set X) (V : Λ → Set X) (W : K → Set X)
    (hV : ∀ a, IsOpen (V a)) (hW : ∀ k, IsOpen (W k))
    (ρ : K → Λ) (hWV : ∀ k, W k ⊆ V (ρ k))
    (T : ∀ a b, StalkOverlapPoints Z V a b → Matrix ι ι ℂ)
    (σ : Λ → X → EuclideanSpace ℂ ι)
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (σ a) (V a)) :
    (fixedSectionStalkPullback 𝓘(ℂ, E) Z V W hV hW ρ hWV T).system
      (sectionPolynomialSystem Z V hV T σ hσ) =
    sectionPolynomialSystem Z W hW (refinedSectionStalkTransition Z V W ρ hWV T)
      (fun k => σ (ρ k)) (fun k => (hσ (ρ k)).mono (hWV k)) := by
  funext k i
  apply Subtype.ext
  change restrictFunctionGerm _
    ((fun x => normalEuclideanBasis.repr (σ (ρ k) x) i) : Germ (𝓝ˢ (V (ρ k))) ℂ) =
    ((fun x => normalEuclideanBasis.repr (σ (ρ k) x) i) : Germ (𝓝ˢ (W k)) ℂ)
  simp only [restrictFunctionGerm_ofFun]

/-- Actual local ideal generation survives restriction. No replacement
of an analytic defining ideal by just a zero-set assertion is used. -/
theorem prescribed_generation_on_refinement
    (Z : Set X) (V : Λ → Set X) (W : K → Set X)
    (hV : ∀ a, IsOpen (V a)) (hW : ∀ k, IsOpen (W k))
    (ρ : K → Λ) (hWV : ∀ k, W k ⊆ V (ρ k))
    (σ : Λ → X → EuclideanSpace ℂ ι)
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (σ a) (V a))
    (hgen : ∀ a p (hp : p ∈ Z ∩ V a),
      Ideal.span (Set.range (manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp.2)) =
        centerStalkIdeal 𝓘(ℂ, E) Z p) :
    ∀ k p (hp : p ∈ Z ∩ W k),
      Ideal.span (Set.range (manifoldPointCoordinates (W k) (hW k) (σ (ρ k))
        ((hσ (ρ k)).mono (hWV k)) p hp.2)) = centerStalkIdeal 𝓘(ℂ, E) Z p := by
  intro k p hp
  have he : manifoldPointCoordinates (W k) (hW k) (σ (ρ k))
      ((hσ (ρ k)).mono (hWV k)) p hp.2 =
      manifoldPointCoordinates (V (ρ k)) (hV (ρ k)) (σ (ρ k)) (hσ (ρ k)) p (hWV k hp.2) := by
    funext i
    apply Subtype.ext
    rfl
  rw [he]
  exact hgen (ρ k) p ⟨hp.1, hWV k hp.2⟩

/-- All finite orders, including the required first order, survive with
these same functions on these same refined domains. -/
theorem prescribed_type_on_refinement
    (Z : Set X) (V : Λ → Set X) (W : K → Set X)
    (hV : ∀ a, IsOpen (V a)) (hW : ∀ k, IsOpen (W k))
    (ρ : K → Λ) (hWV : ∀ k, W k ⊆ V (ρ k))
    (T : ∀ a b, StalkOverlapPoints Z V a b → Matrix ι ι ℂ)
    (σ : Λ → X → EuclideanSpace ℂ ι)
    (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (σ a) (V a))
    (m : ℕ) (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) m
      (sectionPolynomialSystem Z V hV T σ hσ)) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z W hW
      (refinedSectionStalkTransition Z V W ρ hWV T)) m
      (sectionPolynomialSystem Z W hW (refinedSectionStalkTransition Z V W ρ hWV T)
        (fun k => σ (ρ k)) (fun k => (hσ (ρ k)).mono (hWV k))) := by
  rw [← prescribedSection_pullback_eq Z V W hV hW ρ hWV T σ hσ]
  exact fixedSectionStalkPullback_preserves_type 𝓘(ℂ, E) Z V W hV hW ρ hWV T m
    (sectionPolynomialSystem Z V hV T σ hσ) ht

end
end Ueda
