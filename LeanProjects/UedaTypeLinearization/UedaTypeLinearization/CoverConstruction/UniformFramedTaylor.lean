module

public import UedaTypeLinearization.CoverConstruction.OriginalFramedTaylorData

/-! One bound for the same finite cover, and total unitary representatives
of the prescribed scalar transitions. All ordinary Taylor data then have
the quantifier order and domains of the existing PreparedCover fields. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.RankOne
noncomputable section
set_option backward.isDefEq.respectTransparency false

def scalarUnitary (t : ℂ) (ht : ‖t‖ = 1) : Matrix.unitaryGroup (Fin 1) ℂ :=
  ⟨fun _ _ => t, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_one, Matrix.one_apply, ite_true]
    rw [RCLike.star_def, RCLike.conj_mul, ht]
    norm_num⟩

@[simp] theorem scalarUnitary_entry (t : ℂ) (ht : ‖t‖ = 1) (i j : Fin 1) :
    (scalarUnitary t ht).val i j = t := rfl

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

theorem compact_closure (i : G.Index) : IsCompact (closure (G.domain i)) := by
  cases i with
  | inl j => exact G.family.traced.compact_closure j
  | inr j => exact (G.mixed.shrinking.regular_domain_compact_closure
      G.mixed.width G.mixed.width_pos G.mixed.width_lt j).1

theorem closure_subordinate_auxiliary (i : G.Index) :
    closure (G.domain i) ⊆ A.domain (G.auxiliaryIndex i) := by
  cases i with
  | inl j => exact G.family.traced.family.closure_subordinate j
  | inr j => exact (G.mixed.shrinking.regular_domain_compact_closure
      G.mixed.width G.mixed.width_pos G.mixed.width_lt j).2.trans j.val.subordinate

theorem exists_uniform_equation_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i y, y ∈ G.domain i → ‖G.func i y‖ ≤ B := by
  classical
  have hlocal (i : G.Index) : ∃ b : ℝ, ∀ y ∈ G.domain i, ‖G.func i y‖ ≤ b := by
    obtain ⟨b, hb⟩ := (G.compact_closure i).exists_bound_of_continuousOn
      ((A.holomorphic (G.auxiliaryIndex i)).continuousOn.mono (G.closure_subordinate_auxiliary i))
    exact ⟨b, fun y hy => hb y (subset_closure hy)⟩
  choose b hb using hlocal
  refine ⟨∑ i, max 0 (b i), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro i y hy
  exact (hb i y hy).trans ((le_max_right 0 (b i)).trans
    (Finset.single_le_sum (fun a _ => le_max_left 0 (b a)) (Finset.mem_univ i)))

def equationBound : ℝ := Classical.choose G.exists_uniform_equation_bound

theorem equationBound_nonneg : 0 ≤ G.equationBound :=
  (Classical.choose_spec G.exists_uniform_equation_bound).1

theorem equationBound_spec (i : G.Index) (y : X) (hy : y ∈ G.domain i) :
    ‖G.func i y‖ ≤ G.equationBound :=
  (Classical.choose_spec G.exists_uniform_equation_bound).2 i y hy

def taylorBound : ℝ := G.equationBound + G.eta

theorem taylorBound_pos : 0 < G.taylorBound :=
  add_pos_of_nonneg_of_pos G.equationBound_nonneg G.eta_pos

def unitaryTransition (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (i k : G.Index) (x : X) : Matrix.unitaryGroup (Fin 1) ℂ := by
  classical
  exact if hx : x ∈ G.domain i ∩ G.domain k then
    RankOne.scalarUnitary (T (G.source i) (G.source k) x) (G.transition_unit_norm T hunit i k x hx)
  else 1

theorem unitaryTransition_entry (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (i k : G.Index) (x : X) (hx : x ∈ G.domain i ∩ G.domain k) (a b : Fin 1) :
    (G.unitaryTransition T hunit i k x).val a b = T (G.source i) (G.source k) x := by
  simp [unitaryTransition, hx]

theorem unitaryTransition_matches (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (i k : G.Index) (x : StalkOverlapPoints C G.domain i k) :
    (G.unitaryTransition T hunit i k x).val = G.matrixTransition T i k x := by
  ext a b
  exact G.unitaryTransition_entry T hunit i k x x.property.2 a b

theorem testing_center_of_membership (j : ↥G.regularSet) {x : X}
    (hx : x ∈ C ∩ G.domain (Sum.inr j)) : x ∈ G.mixed.center (Sum.inr j) := by
  rw [G.mixed.center_eq_inter]
  exact hx

/-- The exact regular-source quantification needed by PreparedCover.L. -/
def regularModelAt (N : ℕ) (i k : G.Index) (x : X) (hi : G.mixed.regular i)
    (hxi : x ∈ C ∩ G.domain i) (hxk : x ∈ G.mixed.shrinking.star k) :
    OriginalRegularTaylorModel (ι := Fin 1) N := by
  cases i with
  | inl a => exact False.elim hi
  | inr j => exact G.originalTaylorModel N j k x ⟨G.testing_center_of_membership j hxi, hxk⟩

def regularRestrictionAt (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (N : ℕ) (i k : G.Index) (x : X) (hi : G.mixed.regular i)
    (hxi : x ∈ C ∩ G.domain i) (hxk : x ∈ G.mixed.shrinking.star k) :
    RegularSliceRestriction
      (fixedSectionStalkCover 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen (G.matrixTransition T)) i k
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      (G.regularModelAt N i k x hi hxi hxk) (G.unitaryTransition T hunit i k x) := by
  cases i with
  | inl a => exact False.elim hi
  | inr j =>
    exact G.actualSliceRestriction T N j k x ⟨G.testing_center_of_membership j hxi, hxk⟩
      (G.unitaryTransition T hunit (Sum.inr j) k x)
      (G.unitaryTransition_entry T hunit (Sum.inr j) k x
        (G.testing_point_domains j k ⟨G.testing_center_of_membership j hxi, hxk⟩) 0 0)

/-- Full ordinary data, on the original domains, simultaneously for all
orders and every regular source/target testing pair. M is constructed
once from the finite cover, before any Taylor order or coefficient family. -/
def regularOrdinaryAt (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (N : ℕ) (i k : G.Index) (x : X) (hi : G.mixed.regular i)
    (hxi : x ∈ C ∩ G.domain i) (hxk : x ∈ G.mixed.shrinking.star k) :
    OriginalCoefficientTaylorData C G.domain G.isOpen (G.matrixTransition T)
      G.mixed.regular G.mixed.retraction
      (sectionPolynomialSystem C G.domain G.isOpen (G.matrixTransition T) G.tuple G.tuple_holomorphic)
      i k x (G.regularModelAt N i k x hi hxi hxk) (G.unitaryTransition T hunit i k x)
      (G.regularRestrictionAt T hunit N i k x hi hxi hxk) G.taylorBound G.eta := by
  cases i with
  | inl a => exact False.elim hi
  | inr j =>
    exact G.originalCoefficientData T hframe hunit N j k x
      ⟨G.testing_center_of_membership j hxi, hxk⟩ (G.unitaryTransition T hunit (Sum.inr j) k x)
      (G.unitaryTransition_entry T hunit (Sum.inr j) k x
        (G.testing_point_domains j k ⟨G.testing_center_of_membership j hxi, hxk⟩) 0 0)
      G.equationBound (G.equationBound_spec k)

theorem radius_constant :
    0 < G.eta⁻¹ ∧ Real.sqrt (Fintype.card (Fin 1) : ℝ) / G.eta ≤ G.eta⁻¹ := by
  constructor
  · exact inv_pos.mpr G.eta_pos
  · simp [one_div]

end
end Ueda.Geometry.FramedMixedCover
