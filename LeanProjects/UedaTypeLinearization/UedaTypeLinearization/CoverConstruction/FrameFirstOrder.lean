module

public import UedaTypeLinearization.CoverConstruction.PrescribedFrameRepresentatives
public import UedaTypeLinearization.CoverConstruction.PrescribedRefinementData

/-!
# From conormal frames to the actual first-order system

The frame relation is an equality in the actual conormal module, not a
point-value identity. Generation and the discrepancy-in-I-squared condition
are derived here, then fed into the verified Round16 product-ideal theorem.

The visible inputs still require actual holomorphic representatives of a
coherent frame on each patch. The local germ theorem does not by itself
provide a simultaneous choice for arbitrary pointwise frame families.
-/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda
noncomputable section

variable {E X Λ K : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

variable (Z : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
  (σ : Λ → X → EuclideanSpace ℂ (Fin 1))
  (hσ : ∀ a, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin 1)) ∞ (σ a) (V a))

/-- The actual scalar point germ of the same tuple used by Round16. -/
def framePointCoordinate (a : Λ) (p : X) (hp : p ∈ V a) :
    HolomorphicAlong 𝓘(ℂ, E) {p} :=
  manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp 0

theorem framePointCoordinate_range (a : Λ) (p : X) (hp : p ∈ V a) :
    Set.range (manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp) =
      {framePointCoordinate V hV σ hσ a p hp} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · intro hy
    exact ⟨0, (mem_singleton_iff.mp hy).symm⟩

variable
  (hmem : ∀ a p (hp : p ∈ Z ∩ V a),
    framePointCoordinate V hV σ hσ a p hp.2 ∈ centerStalkIdeal 𝓘(ℂ, E) Z p)
  (F : ∀ a p (_hp : p ∈ Z ∩ V a), ConormalFrame (centerStalkIdeal 𝓘(ℂ, E) Z p))
  (hlift : ∀ a p (hp : p ∈ Z ∩ V a),
    (centerStalkIdeal 𝓘(ℂ, E) Z p).toCotangent
      ⟨framePointCoordinate V hV σ hσ a p hp.2, hmem a p hp⟩ = F a p hp 1)

include hlift

/-- The prescribed representatives generate the defining ideals; this
property is no longer requested separately for the prescribed functions. -/
theorem prescribed_frame_generators
    (hfg : ∀ a p (_hp : p ∈ Z ∩ V a), (centerStalkIdeal 𝓘(ℂ, E) Z p).FG) :
    ∀ a p (hp : p ∈ Z ∩ V a),
      Ideal.span (Set.range (manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p hp.2)) =
        centerStalkIdeal 𝓘(ℂ, E) Z p := by
  intro a p hp
  rw [framePointCoordinate_range]
  exact conormal_lift_generates (centerStalkIdeal 𝓘(ℂ, E) Z p)
    (ne_top_of_le_ne_top (holomorphicVanishingIdeal_point_ne_top 𝓘(ℂ, E) p)
      (centerStalkIdeal_le_maximal 𝓘(ℂ, E) Z p hp.1))
    (hfg a p hp) (F a p hp)
    ⟨framePointCoordinate V hV σ hσ a p hp.2, hmem a p hp⟩ (hlift a p hp)

variable (T : ∀ a b, StalkOverlapPoints Z V a b → Matrix (Fin 1) (Fin 1) ℂ)
  (hframe : ∀ a b (p : StalkOverlapPoints Z V a b),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p : X))
      (holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p 0 0))) •
        F b p ⟨p.property.1, p.property.2.2⟩ 1 =
      F a p ⟨p.property.1, p.property.2.1⟩ 1)

include hframe

/-- The frame transition yields the I-squared discrepancy of the same
ambient functions. No assumption about pointwise complex values is used. -/
theorem prescribed_frame_firstOrder :
    ∀ a b (p : StalkOverlapPoints Z V a b) i,
      (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p i l) *
        manifoldPointCoordinates (V b) (hV b) (σ b) (hσ b) p p.property.2.2 l) -
        manifoldPointCoordinates (V a) (hV a) (σ a) (hσ a) p p.property.2.1 i ∈
          centerStalkIdeal 𝓘(ℂ, E) Z (p : X) ^ 2 := by
  intro a b p i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [Fin.sum_univ_one]
  apply (conormal_transition_iff (centerStalkIdeal 𝓘(ℂ, E) Z (p : X))
    ⟨framePointCoordinate V hV σ hσ a p p.property.2.1,
      hmem a p ⟨p.property.1, p.property.2.1⟩⟩
    ⟨framePointCoordinate V hV σ hσ b p p.property.2.2,
      hmem b p ⟨p.property.1, p.property.2.2⟩⟩
    (holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T a b p 0 0))).mp
  rw [hlift a p ⟨p.property.1, p.property.2.1⟩,
    hlift b p ⟨p.property.1, p.property.2.2⟩]
  exact hframe a b p

/-- The actual product-ideal `HasType 1`, obtained from the conormal
frame. The finite-generation condition needed for product ideals is proved
from the individual rank-one lifts before the Round16 theorem is applied. -/
theorem prescribed_frame_hasType
    (hfg : ∀ a p (_hp : p ∈ Z ∩ V a), (centerStalkIdeal 𝓘(ℂ, E) Z p).FG) :
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1
      (sectionPolynomialSystem Z V hV T σ hσ) :=
  prescribed_firstOrder_hasType Z V hV T σ hσ
    (prescribed_frame_generators Z V hV σ hσ hmem F hlift hfg)
    (prescribed_frame_firstOrder Z V hV σ hσ hmem F hlift T hframe)

/-- Arbitrary actual open refinements keep these same functions and the
same transitions. This applies in particular to the Round16 mixed cover. -/
theorem prescribed_frame_data_on_refinement
    (hfg : ∀ a p (_hp : p ∈ Z ∩ V a), (centerStalkIdeal 𝓘(ℂ, E) Z p).FG)
    (W : K → Set X) (hW : ∀ k, IsOpen (W k))
    (ρ : K → Λ) (hWV : ∀ k, W k ⊆ V (ρ k)) :
    (∀ k p (hp : p ∈ Z ∩ W k),
      Ideal.span (Set.range (manifoldPointCoordinates (W k) (hW k) (σ (ρ k))
        ((hσ (ρ k)).mono (hWV k)) p hp.2)) = centerStalkIdeal 𝓘(ℂ, E) Z p) ∧
    HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z W hW
      (refinedSectionStalkTransition Z V W ρ hWV T)) 1
      (sectionPolynomialSystem Z W hW (refinedSectionStalkTransition Z V W ρ hWV T)
        (fun k => σ (ρ k)) (fun k => (hσ (ρ k)).mono (hWV k))) := by
  exact ⟨prescribed_generation_on_refinement Z V W hV hW ρ hWV σ hσ
      (prescribed_frame_generators Z V hV σ hσ hmem F hlift hfg),
    prescribed_type_on_refinement Z V W hV hW ρ hWV T σ hσ 1
      (prescribed_frame_hasType Z V hV σ hσ hmem F hlift T hframe hfg)⟩

end
end Ueda
