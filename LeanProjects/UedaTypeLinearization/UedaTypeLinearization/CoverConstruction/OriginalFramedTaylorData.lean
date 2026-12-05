module

public import UedaTypeLinearization.CoverConstruction.ActualRankOneCoefficient

/-! Full ordinary coefficient Taylor data, for every actual bounded
ambient coefficient family on the same framed mixed cover. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.RankOne
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X E J : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] {V : J → Set X} {q : ℕ}

theorem sectionCoefficient_representative
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, E) V q)
    (hV : ∀ k, IsOpen (V k)) (k : J) (i : Fin 1) (d : Fin 1 →₀ ℕ) :
    (F.sectionCoefficientPolynomial hV k i).coeff d =
      HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun y => (F.polynomial k y i).coeff d)
        (contMDiffOn_near_subset _ (hV k) subset_rfl _ (F.holomorphic k i d)) := by
  apply holomorphic_open_section_ext 𝓘(ℂ, E) (V k) (hV k)
  intro y hy
  have h := congrArg (fun P : MvPolynomial (Fin 1) ℂ => P.coeff d)
    (F.sectionCoefficientPolynomial_value hV k i y hy)
  change holomorphicValue 𝓘(ℂ, E) y hy _ = (F.polynomial k y i).coeff d
  simpa only [MvPolynomial.coeff_map] using h

end
end Ueda.RankOne

namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

theorem source_coefficient_restriction {q : ℕ}
    (F : AmbientPolynomialFamily (ι := Fin 1) 𝓘(ℂ, ℂ × ℂ) G.domain q)
    (hbase : F.BaseOnly 𝓘(ℂ, ℂ × ℂ) C G.domain G.mixed.regular G.mixed.retraction)
    (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (i : Fin 1) (d : Fin 1 →₀ ℕ) :
    G.sliceSection j x hx.1 _ (G.testing_point_domains j k hx).1
      ((F.sectionCoefficientPolynomial G.isOpen (Sum.inr j) i).coeff d) =
        Transverse.scalar ((F.polynomial (Sum.inr j) x i).coeff d) := by
  rw [RankOne.sectionCoefficient_representative]
  apply Subtype.ext
  rw [G.sliceSection_representative j x hx.1 _ _ _
    (fun y => (F.polynomial (Sum.inr j) y i).coeff d) rfl]
  apply Germ.coe_eq.mpr
  simp only [nhdsSet_singleton]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self G.eta_pos)] with w hw
  have hy := (G.transverseSlice_testing j k hx (ball_subset_closedBall hw)).1
  have hb := hbase (Sum.inr j) (show G.mixed.regular (Sum.inr j) from trivial)
    (G.transverseSlice j x w) hy
  change F.polynomial (Sum.inr j) (G.transverseSlice j x w) =
    F.polynomial (Sum.inr j) ((G.regularPatch j).projection (G.transverseSlice j x w)) at hb
  have hproj : (G.regularPatch j).projection (G.transverseSlice j x w) = x :=
    Transverse.projection_slice (G.regularPatch j) hx.1 (lt_trans hw G.eta_lt_width)
  rw [hproj] at hb
  exact congrArg (fun P : Fin 1 → MvPolynomial (Fin 1) ℂ => (P i).coeff d) hb

def originalCoefficientData (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (N : ℕ) (j : ↥G.regularSet) (k : G.Index) (x : X)
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (hU : U.val 0 0 = T (G.source (Sum.inr j)) (G.source k) x)
    (B : ℝ) (hB : ∀ y ∈ G.domain k, ‖G.func k y‖ ≤ B) :
    OriginalCoefficientTaylorData C G.domain G.isOpen (G.matrixTransition T)
      G.mixed.regular G.mixed.retraction
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (Sum.inr j) k x (G.originalTaylorModel N j k x hx) U
      (G.actualSliceRestriction T N j k x hx U hU) (B + G.eta) G.eta where
  P := G.transitionPolynomial T j k x
  homogeneous := G.transitionPolynomial_homogeneous T j k x
  transition_residual := G.transitionPolynomial_residual T hframe N j k x hx U hU
  transition_cauchy m d _ := G.transitionPolynomial_cauchy T hunit j k hx hB m d
  source_coefficient F hbase i d := G.source_coefficient_restriction F hbase j k x hx i d
  target F _ _ B _ hB := G.actualCoefficientData T N F j k x hx U hU B hB

end
end Ueda.Geometry.FramedMixedCover
