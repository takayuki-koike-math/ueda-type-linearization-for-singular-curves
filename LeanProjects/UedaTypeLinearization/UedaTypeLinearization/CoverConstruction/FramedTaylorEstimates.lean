module

public import UedaTypeLinearization.CoverConstruction.RegularSliceTaylor

/-! Taylor expansion on the common transverse radius of the SAME framed
mixed cover. The target can be a singular or regular member of that cover.
Only a bound for the actual function is an input to the coefficient bound. -/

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

def regularPatch (j : ↥G.regularSet) : Extension.RegularProductChart C :=
  G.mixed.shrinking.regularPatch G.mixed.width G.mixed.width_pos G.mixed.width_lt j

def transverseSlice (j : ↥G.regularSet) (x : X) : ℂ → X :=
  Transverse.slice (G.regularPatch j) x

theorem transverseSlice_zero (j : ↥G.regularSet) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j)) : G.transverseSlice j x 0 = x :=
  Transverse.slice_zero _ hx

theorem transverseSlice_testing (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) :
    MapsTo (G.transverseSlice j x) (closedBall 0 G.eta)
      (G.domain (Sum.inr j) ∩ G.domain k) := G.all_target_testing j k x hx

theorem transverseSlice_source (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {w : ℂ} (hw : w ∈ closedBall 0 G.eta) :
    G.func (Sum.inr j) (G.transverseSlice j x w) = w := by
  calc
    G.func (Sum.inr j) (G.transverseSlice j x w) =
        (G.regularPatch j).normalCoordinate (G.transverseSlice j x w) :=
      (G.regular_equation j ((G.transverseSlice_testing j k hx hw).1)).symm
    _ = w := Transverse.normalCoordinate_slice _ hx.1.2 (lt_of_le_of_lt hw G.eta_lt_width)

theorem transverse_differentiable (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (G.domain k)) :
    DifferentiableOn ℂ (f ∘ G.transverseSlice j x) (closedBall 0 G.eta) :=
  Transverse.restricted_differentiable _ hx.1.2 G.eta_lt_width hf
    (fun _ hw => (G.transverseSlice_testing j k hx hw).2)

def transverseCoefficient (j : ↥G.regularSet) (x : X) (f : X → ℂ) (n : ℕ) : ℂ :=
  Transverse.coefficient (f ∘ G.transverseSlice j x) n

theorem transverse_hasSum (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (G.domain k))
    {w : ℂ} (hw : w ∈ ball 0 G.eta) :
    HasSum (fun n => G.transverseCoefficient j x f n * w ^ n) (f (G.transverseSlice j x w)) :=
  Transverse.hasSum_coefficients ((G.transverse_differentiable j k hx hf).mono ball_subset_closedBall) hw

theorem transverse_coefficient_bound (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f (G.domain k))
    {B : ℝ} (hB : ∀ y ∈ G.domain k, ‖f y‖ ≤ B) (n : ℕ) :
    ‖G.transverseCoefficient j x f n‖ ≤ B / G.eta ^ n :=
  Transverse.coefficient_bound G.eta_pos (G.transverse_differentiable j k hx hf)
    (fun w hw => hB _ ((G.transverseSlice_testing j k hx (sphere_subset_closedBall hw)).2)) n

theorem transverse_coefficient_zero (j : ↥G.regularSet) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j)) (f : X → ℂ) :
    G.transverseCoefficient j x f 0 = f x := by
  rw [transverseCoefficient, Transverse.coefficient_zero, Function.comp_apply,
    G.transverseSlice_zero j hx]

theorem source_transverse_coefficients (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k) (n : ℕ) :
    G.transverseCoefficient j x (G.func (Sum.inr j)) n = if n = 1 then 1 else 0 := by
  have he : G.func (Sum.inr j) ∘ G.transverseSlice j x =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self G.eta_pos)] with w hw
    exact G.transverseSlice_source j k hx (ball_subset_closedBall hw)
  unfold transverseCoefficient
  rw [Transverse.coefficient_congr he, Transverse.coefficient, iteratedDeriv_id]
  split_ifs <;> simp_all

/-- The actual target defining function, including a singular target,
has its own Taylor expansion on the common radius. -/
theorem target_hasSum (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {w : ℂ} (hw : w ∈ ball 0 G.eta) :
    HasSum (fun n => G.transverseCoefficient j x (G.func k) n * w ^ n)
      (G.func k (G.transverseSlice j x w)) :=
  G.transverse_hasSum j k hx (G.holomorphic k) hw

/-- Base-only source coefficients are constant on the same transverse
disc. Their positive Taylor coefficients vanish. -/
theorem baseOnly_transverse_coefficients (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    (f : X → ℂ) (hbase : EqOn f (f ∘ (G.regularPatch j).projection) (G.domain (Sum.inr j)))
    (n : ℕ) : G.transverseCoefficient j x f n = if n = 0 then f x else 0 := by
  have he : f ∘ G.transverseSlice j x =ᶠ[𝓝 0] fun _ => f x := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self G.eta_pos)] with w hw
    change f (G.transverseSlice j x w) = _
    rw [hbase (G.transverseSlice_testing j k hx (ball_subset_closedBall hw)).1]
    change f ((G.regularPatch j).projection (G.transverseSlice j x w)) = _
    exact congrArg f (Transverse.projection_slice (G.regularPatch j) hx.1
      (lt_trans hw G.eta_lt_width))
  unfold transverseCoefficient
  rw [Transverse.coefficient_congr he]
  simp only [Transverse.coefficient, iteratedDeriv_const]
  split_ifs <;> simp_all

/-- Local constancy on the ambient overlap implies constancy along this
connected testing disc, while different overlap components remain allowed. -/
theorem transverse_transition_eq (T : Λ → Λ → X → ℂ)
    (hlc : ∀ a b, IsLocallyConstant (fun y : ↥(V a ∩ V b) => T a b y))
    (j : ↥G.regularSet) (k : G.Index) {x : X}
    (hx : x ∈ G.mixed.center (Sum.inr j) ∩ G.mixed.shrinking.star k)
    {w : ℂ} (hw : w ∈ closedBall 0 G.eta) :
    T (G.source (Sum.inr j)) (G.source k) (G.transverseSlice j x w) =
      T (G.source (Sum.inr j)) (G.source k) x := by
  letI : PreconnectedSpace ↥(closedBall (0 : ℂ) G.eta) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) G.eta).isPreconnected
  let γ : ↥(closedBall (0 : ℂ) G.eta) → ↥(G.domain (Sum.inr j) ∩ G.domain k) :=
    fun z => ⟨G.transverseSlice j x z, G.transverseSlice_testing j k hx z.property⟩
  have hc : Continuous γ :=
    (continuousOn_iff_continuous_domRestrict.mp
      (Transverse.slice_holomorphic (G.regularPatch j) hx.1.2 G.eta_lt_width).continuousOn).subtype_mk _
  have h := ((G.transition_locally_constant T hlc (Sum.inr j) k).comp_continuous hc).apply_eq_of_preconnectedSpace
    ⟨w, hw⟩ ⟨0, mem_closedBall_self G.eta_pos.le⟩
  change T _ _ (G.transverseSlice j x w) = T _ _ (G.transverseSlice j x 0) at h
  rwa [G.transverseSlice_zero j hx.1] at h

end
end Ueda.Geometry.FramedMixedCover
