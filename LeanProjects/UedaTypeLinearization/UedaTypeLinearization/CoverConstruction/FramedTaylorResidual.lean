module

public import UedaTypeLinearization.CoverConstruction.FramedSliceRestriction

/-! The finite transition residual of the original defining equations,
in the actual transverse holomorphic local ring and its ideal powers. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def transitionGerm (T : Λ → Λ → X → ℂ) (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) : Transverse.LocalRing :=
  G.sliceSection j x hx.1 (G.domain (Sum.inr j) ∩ G.domain k) (G.testing_point_domains j k hx)
    (HolomorphicAlong.ofFun 𝓘(ℂ, ℂ × ℂ) (G.transitionError T j k x)
      (contMDiffOn_near_subset _ ((G.isOpen _).inter (G.isOpen _)) subset_rfl _
        (G.transitionError_holomorphic T j k x)))

theorem transitionGerm_coefficient (T : Λ → Λ → X → ℂ)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (n : ℕ) :
    Transverse.germCoefficient (G.transitionGerm T j k x hx) n =
      G.transverseCoefficient j x (G.transitionError T j k x) n := rfl

theorem transitionGerm_eq (T : Λ → Λ → X → ℂ) (N : ℕ)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x) (o : Fin 1) :
    ((G.originalTaylorModel N j k x hx).scalar.mapMatrix U.val).mulVec
      (G.originalTaylorModel N j k x hx).target o - (G.originalTaylorModel N j k x hx).source o =
        G.transitionGerm T j k x hx := by
  have ho : o = 0 := Subsingleton.elim _ _
  subst o
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, RingHom.mapMatrix_apply,
    originalTaylorModel, Matrix.map_apply, hU]
  rw [← G.sliceSection_source j k hx]
  apply Subtype.ext
  rfl

theorem transitionPolynomial_residual (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (N : ℕ) (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x) (o : Fin 1) :
    let L := G.originalTaylorModel N j k x hx
    ((L.scalar.mapMatrix U.val).mulVec L.target o - L.source o) -
      (∑ m ∈ Finset.range (N + 1),
        MvPolynomial.eval₂Hom L.scalar L.source (G.transitionPolynomial T j k x m o)) ∈
          L.ideal ^ (N + 1) := by
  dsimp only
  rw [G.transitionGerm_eq T N j k x hx U hU o]
  have hfirst := G.transitionError_first_coefficients T hframe j k hx
  have h := Transverse.shifted_finite_remainder (G.transitionGerm T j k x hx) 2 (N + 1) (by
    intro n hn
    rw [G.transitionGerm_coefficient]
    interval_cases n <;> tauto)
  simpa only [originalTaylorModel, transitionPolynomial, Transverse.eval_homogeneousPolynomial,
    transitionGerm_coefficient, transitionHigherCoefficient] using h

end
end Ueda.Geometry.FramedMixedCover
