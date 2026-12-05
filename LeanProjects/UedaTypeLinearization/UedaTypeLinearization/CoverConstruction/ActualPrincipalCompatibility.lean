module

public import UedaTypeLinearization.CoverConstruction.PolynomialCoefficientFrames

/-! The universal Taylor comparison now lands in the completed actual
coefficient sheaf and its actual polynomial frames. This supplies the
original-coordinate compatibility RECORD for every regular testing pair. -/

@[expose] public section
open Set TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
  (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

theorem principal_polynomial_slice (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (q : ℕ)
    (f : GradedGerm.Orders (E := ℂ × ℂ) C q
      (centerOpen C (G.domain (Sum.inr j)) (G.isOpen (Sum.inr j)) ⊓
        centerOpen C (G.domain k) (G.isOpen k))) :
    (G.polynomialFrameSheaf T hframe hunit q).coordinates (Sum.inr j) _ inf_le_left
      ((G.coherentGradedPrincipal T hframe hT q).principal (Sum.inr j) _ inf_le_left f) x =
      normalPrincipalPolynomial (Transverse.finiteTaylor q)
        (fun i => G.slicePointPullback j x hx.1
          (regionVectorToOverlap G.domain G.isOpen (G.matrixTransition T) (Sum.inr j) k f.val i
            ⟨x, hx.1.1, G.testing_point_domains j k hx⟩)) := by
  rw [← G.coherent_principal_slice j k x hx q T f]
  change Transverse.homogeneousPolynomial q
    (Conormal.scalarFunction C _
      (TwistedGraded.coefficientEquiv (G.gradedGenerator (Sum.inr j)) q _ inf_le_left
        (TwistedGraded.principal (G.gradedGenerator (Sum.inr j)) q _ inf_le_left f)) x) = _
  rw [TwistedGraded.coefficientEquiv_principal]
  rw [Conormal.scalarFunction_at C _ _ ⟨⟨x, hx.1.1⟩, G.testing_point_domains j k hx⟩]
  have he := G.sliceSymbol_eq_frameValue j k x hx q
    ((GradedGerm.principalSection C q _ f).val
      ⟨⟨x, hx.1.1⟩, G.testing_point_domains j k hx⟩)
  funext i
  exact congrArg (fun a => Transverse.homogeneousPolynomial q a i) he.symm

/-- No new compatibility premise: the constructed graded map, constructed
polynomial frame, and original actual slice satisfy the universal record. -/
def originalPrincipalCompatibilityAt
    (q : ℕ) (i k : G.Index) (x : X) (hi : G.mixed.regular i)
    (hxi : x ∈ C ∩ G.domain i) (hxk : x ∈ G.mixed.shrinking.star k) :
    OriginalPrincipalCoordinateCompatibility G.domain G.isOpen (G.matrixTransition T)
      (G.coherentGradedPrincipal T hframe hT q) (G.polynomialFrameSheaf T hframe hunit q)
      i k x (G.regularRestrictionAt T hunit q i k x hi hxi hxk) := by
  cases i with
  | inl a => exact False.elim hi
  | inr j =>
    refine ⟨?_⟩
    intro f
    exact G.principal_polynomial_slice T hframe hunit hT j k x
      ⟨G.testing_center_of_membership j hxi, hxk⟩ q f

end
end Ueda.Geometry.FramedMixedCover
