module

public import UedaTypeLinearization.CoverConstruction.FramedTaylorEstimates

/-! The prescribed conormal transition controls the actual first Taylor
jet on the common transverse disc. Higher transition coefficients satisfy
the Cauchy bound with the same eta; tensor changes of unitary frame have
norm one. No Taylor coefficient array is supplied as an assumption. -/

@[expose] public section
open Set Metric Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry.FramedMixedCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

def transitionError (T : Λ → Λ → X → ℂ) (j : ↥G.regularSet) (k : G.Index) (x y : X) : ℂ :=
  T (G.source (Sum.inr j)) (G.source k) x * G.func k y - G.func (Sum.inr j) y

theorem testing_point_domains (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    x ∈ G.domain (Sum.inr j) ∩ G.domain k := by
  have h := G.transverseSlice_testing j k hx (mem_closedBall_self G.eta_pos.le)
  rwa [G.transverseSlice_zero j hx.1] at h

theorem transitionError_holomorphic (T : Λ → Λ → X → ℂ)
    (j : ↥G.regularSet) (k : G.Index) (x : X) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (G.transitionError T j k x)
      (G.domain (Sum.inr j) ∩ G.domain k) :=
  (contMDiffOn_const.mul ((G.holomorphic k).mono inter_subset_right)).sub
    ((G.holomorphic (Sum.inr j)).mono inter_subset_left)

theorem transitionError_differentiable (T : Λ → Λ → X → ℂ)
    (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    DifferentiableOn ℂ (G.transitionError T j k x ∘ G.transverseSlice j x)
      (closedBall 0 G.eta) :=
  Transverse.restricted_differentiable (G.regularPatch j) hx.1.2 G.eta_lt_width
    (G.transitionError_holomorphic T j k x) (G.transverseSlice_testing j k hx)

/-- Frame compatibility implies absence of constant and linear errors
in the actual transverse Taylor expansion, also for singular targets. -/
theorem transitionError_first_coefficients (T : Λ → Λ → X → ℂ)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    G.transverseCoefficient j x (G.transitionError T j k x) 0 = 0 ∧
      G.transverseCoefficient j x (G.transitionError T j k x) 1 = 0 := by
  have hxd := G.testing_point_domains j k hx
  apply Transverse.first_coefficients_of_center_square (G.regularPatch j) hx.1
    (G.domain (Sum.inr j) ∩ G.domain k) ((G.isOpen _).inter (G.isOpen _)) hxd
    (G.func (Sum.inr j)) (G.transitionError T j k x)
    ((G.holomorphic _).mono inter_subset_left) (G.transitionError_holomorphic T j k x)
  · exact G.generates (Sum.inr j) x ⟨hx.1.1, hxd.1⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self G.eta_pos)] with w hw
    exact G.transverseSlice_source j k hx (ball_subset_closedBall hw)
  · exact G.firstOrder T hframe (Sum.inr j) k x ⟨hx.1.1, hxd⟩

def transitionHigherCoefficient (T : Λ → Λ → X → ℂ)
    (j : ↥G.regularSet) (k : G.Index) (x : X) (m : ℕ) : ℂ :=
  G.transverseCoefficient j x (G.transitionError T j k x) (m + 2)

theorem transitionHigherCoefficient_bound (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖G.func k y‖ ≤ B) (m : ℕ) :
    ‖G.transitionHigherCoefficient T j k x m‖ ≤ (B + G.eta) / G.eta ^ (m + 2) := by
  apply Transverse.coefficient_bound G.eta_pos (G.transitionError_differentiable T j k hx)
  intro w hw
  have hwd := G.transverseSlice_testing j k hx (sphere_subset_closedBall hw)
  have ht := G.transition_unit_norm T hunit (Sum.inr j) k x (G.testing_point_domains j k hx)
  change ‖T _ _ x * G.func k (G.transverseSlice j x w) -
    G.func (Sum.inr j) (G.transverseSlice j x w)‖ ≤ _
  rw [G.transverseSlice_source j k hx (sphere_subset_closedBall hw)]
  calc
    _ ≤ ‖T _ _ x * G.func k (G.transverseSlice j x w)‖ + ‖w‖ := norm_sub_le _ _
    _ = ‖G.func k (G.transverseSlice j x w)‖ + G.eta := by
      rw [norm_mul, ht, one_mul, mem_sphere_zero_iff_norm.mp hw]
    _ ≤ B + G.eta := add_le_add (hB _ hwd.2) le_rfl

/-- In rank one, Hom(N^q,N) transforms by t*(t^-1)^q. -/
def tensorWeight (t : ℂ) (q : ℕ) : ℂ := t * (t⁻¹) ^ q

theorem tensorWeight_norm {t : ℂ} (ht : ‖t‖ = 1) (q : ℕ) : ‖tensorWeight t q‖ = 1 := by
  simp [tensorWeight, norm_mul, norm_pow, norm_inv, ht]

/-- The same B/eta^n estimate applies after the prescribed unitary tensor
change of frame, with no degree-dependent norm loss. -/
theorem transported_coefficient_bound (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (G.domain k))
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖f y‖ ≤ B) {t : ℂ} (ht : ‖t‖ = 1) (q n : ℕ) :
    ‖G.transverseCoefficient j x (fun y => tensorWeight t q * f y) n‖ ≤ B / G.eta ^ n := by
  apply G.transverse_coefficient_bound j k hx (contMDiffOn_const.mul hf)
  intro y hy
  change ‖tensorWeight t q * f y‖ ≤ B
  rw [norm_mul, tensorWeight_norm ht, one_mul]
  exact hB y hy

end
end Ueda.Geometry.FramedMixedCover
