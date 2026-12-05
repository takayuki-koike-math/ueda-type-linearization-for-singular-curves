module

public import UedaTypeLinearization.CoverConstruction.FiniteRegularCover

/-!
# Keep singular centers fixed and shrink regular centers without losing overlaps

Round13, not compiled. Uses the actual finite singular family and actual
regular product charts. The witness-retaining radii are CONSTRUCTED. This is
not a new premise saying that a compatible shrunk cover already exists.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension
noncomputable section
variable {X J K : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

def mixedProvisionalCenters (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).center) (fun k => (R k).intermediatePatch.center)

def mixedInnerCenters (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).center) (fun k => (R k).innerPatch.center)

/-- These radii and their overlap properties are the OUTPUT of the theorem below. -/
structure MixedCenterShrinking (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C) where
  starRadius : K → ℝ
  centerRadius : K → ℝ
  radii : ∀ k, (R k).baseRadius / 4 < starRadius k ∧
    starRadius k < centerRadius k ∧ centerRadius k < (R k).baseRadius / 2
  star_nonempty_iff : ∀ i j,
    ((Sum.elim (fun l => (F.patch l).center)
       (fun k => (R k).zeroSection '' ball (R k).baseCenter (starRadius k)) i) ∩
     (Sum.elim (fun l => (F.patch l).center)
       (fun k => (R k).zeroSection '' ball (R k).baseCenter (starRadius k)) j)).Nonempty ↔
      (mixedProvisionalCenters F R i ∩ mixedProvisionalCenters F R j).Nonempty
  center_nonempty_iff : ∀ i j,
    ((Sum.elim (fun l => (F.patch l).center)
       (fun k => (R k).zeroSection '' ball (R k).baseCenter (centerRadius k)) i) ∩
     (Sum.elim (fun l => (F.patch l).center)
       (fun k => (R k).zeroSection '' ball (R k).baseCenter (centerRadius k)) j)).Nonempty ↔
      (mixedProvisionalCenters F R i ∩ mixedProvisionalCenters F R j).Nonempty

namespace MixedCenterShrinking
variable {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}

def star (A : MixedCenterShrinking F R) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).center)
    (fun k => (R k).zeroSection '' ball (R k).baseCenter (A.starRadius k))

def center (A : MixedCenterShrinking F R) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).center)
    (fun k => (R k).zeroSection '' ball (R k).baseCenter (A.centerRadius k))

theorem star_pos (A : MixedCenterShrinking F R) (k : K) : 0 < A.starRadius k :=
  (div_pos (R k).base_pos (by norm_num) : (0:ℝ) < (R k).baseRadius / 4).trans (A.radii k).1

theorem center_pos (A : MixedCenterShrinking F R) (k : K) : 0 < A.centerRadius k :=
  (A.star_pos k).trans (A.radii k).2.1

theorem center_lt_outer (A : MixedCenterShrinking F R) (k : K) :
    A.centerRadius k < (R k).baseRadius :=
  (A.radii k).2.2.trans (half_lt_self (R k).base_pos)

theorem inner_subset_star (A : MixedCenterShrinking F R) (i : J ⊕ K) :
    mixedInnerCenters F R i ⊆ A.star i := by
  cases i with
  | inl j => exact Subset.rfl
  | inr k =>
      change (R k).innerPatch.center ⊆ (R k).zeroSection '' ball (R k).baseCenter (A.starRadius k)
      rw [(R k).inner_center_eq]
      exact image_mono (ball_subset_ball (A.radii k).1.le)

theorem star_subset_center (A : MixedCenterShrinking F R) (i : J ⊕ K) :
    A.star i ⊆ A.center i := by
  cases i with
  | inl j => exact Subset.rfl
  | inr k => exact image_mono (ball_subset_ball (A.radii k).2.1.le)

theorem center_subset_provisional (A : MixedCenterShrinking F R) (i : J ⊕ K) :
    A.center i ⊆ mixedProvisionalCenters F R i := by
  cases i with
  | inl j => exact Subset.rfl
  | inr k =>
      change (R k).zeroSection '' ball (R k).baseCenter (A.centerRadius k) ⊆
        (R k).intermediatePatch.center
      rw [(R k).intermediate_center_eq]
      exact image_mono (ball_subset_ball (A.radii k).2.2.le)

/-- Closed zero-section discs are compact and stay in the provisional center. -/
theorem compact_zero_disc (A : MixedCenterShrinking F R) (k : K) :
    IsCompact ((R k).zeroSection '' closedBall (R k).baseCenter (A.centerRadius k)) ∧
    (R k).zeroSection '' closedBall (R k).baseCenter (A.centerRadius k) ⊆
      mixedProvisionalCenters F R (Sum.inr k) := by
  refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
    ((R k).continuousOn_zeroSection_closedBall _ (A.center_lt_outer k)), ?_⟩
  change (R k).zeroSection '' closedBall (R k).baseCenter (A.centerRadius k) ⊆
    (R k).intermediatePatch.center
  rw [(R k).intermediate_center_eq]
  exact image_mono (closedBall_subset_ball (A.radii k).2.2)

theorem star_closure_subset_center (A : MixedCenterShrinking F R) (k : K) :
    closure (A.star (Sum.inr k)) ⊆ A.center (Sum.inr k) ∧
      IsCompact (closure (A.star (Sum.inr k))) := by
  exact Ueda.Cover.closure_image_ball_subset_and_compact (R k).zeroSection (R k).baseCenter
    (A.starRadius k) (A.centerRadius k) (A.radii k).2.1
    ((R k).continuousOn_zeroSection_closedBall _ (A.center_lt_outer k))

theorem center_closure_subset_provisional (A : MixedCenterShrinking F R) (k : K) :
    closure (A.center (Sum.inr k)) ⊆ mixedProvisionalCenters F R (Sum.inr k) ∧
      IsCompact (closure (A.center (Sum.inr k))) := by
  have h := Ueda.Cover.closure_image_ball_subset_and_compact (R k).zeroSection (R k).baseCenter
    (A.centerRadius k) ((R k).baseRadius/2) (A.radii k).2.2
    ((R k).continuousOn_zeroSection_closedBall _ (half_lt_self (R k).base_pos))
  change closure (A.center (Sum.inr k)) ⊆ (R k).intermediatePatch.center ∧ _
  rw [(R k).intermediate_center_eq]
  exact h

theorem star_covers_of_inner_cover (A : MixedCenterShrinking F R)
    (hcover : C ⊆ ⋃ i, mixedInnerCenters F R i) : C ⊆ ⋃ i, A.star i :=
  Ueda.Cover.cover_of_inner_subsets _ _ hcover A.inner_subset_star

end MixedCenterShrinking

/-- Apply the finite-witness construction to a mixed singular/regular family.
No symmetry of an arbitrarily selected witness is presumed. -/
theorem exists_mixedCenterShrinking (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C) : Nonempty (MixedCenterShrinking F R) := by
  classical
  let U := mixedProvisionalCenters F R
  let fixed : J ⊕ K → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let φ : J ⊕ K → ℂ → X := Sum.elim (fun j _ => p j) (fun k => (R k).zeroSection)
  let π : J ⊕ K → X → ℂ := Sum.elim (fun _ _ => 0) (fun k x => ((R k).chart x).1)
  let c : J ⊕ K → ℂ := Sum.elim (fun _ => 0) (fun k => (R k).baseCenter)
  let ri : J ⊕ K → ℝ := Sum.elim (fun _ => 1) (fun k => (R k).baseRadius/4)
  let ro : J ⊕ K → ℝ := Sum.elim (fun _ => 2) (fun k => (R k).baseRadius/2)
  have hi : ∀ i, ¬fixed i → 0 < ri i ∧ ri i < ro i := by
    intro i hn
    cases i with
    | inl j => exact (hn trivial).elim
    | inr k => dsimp [ri, ro]; constructor <;> linarith [(R k).base_pos]
  have himage : ∀ i, ¬fixed i → φ i '' ball (c i) (ro i) = U i := by
    intro i hn
    cases i with
    | inl j => exact (hn trivial).elim
    | inr k => exact (R k).intermediate_center_eq.symm
  have hc : ∀ i, ¬fixed i → ∀ x ∈ U i, π i x ∈ ball (c i) (ro i) := by
    intro i hn x hx
    cases i with
    | inl j => exact (hn trivial).elim
    | inr k => exact hx.2.2.1
  have hb : ∀ i, ¬fixed i → ∀ x ∈ U i, φ i (π i x) = x := by
    intro i hn x hx
    cases i with
    | inl j => exact (hn trivial).elim
    | inr k => exact (R k).intermediatePatch.projection_fixes_center hx
  obtain ⟨rs, rc, hrad, _, _, _, _, hstar, hcenter⟩ :=
    Ueda.Cover.exists_mixed_disc_shrinking U fixed φ π c ri ro hi himage hc hb
  refine ⟨{
    starRadius := fun k => rs (Sum.inr k)
    centerRadius := fun k => rc (Sum.inr k)
    radii := fun k => hrad (Sum.inr k) (by simp [fixed])
    star_nonempty_iff := ?_
    center_nonempty_iff := ?_
  }⟩
  · intro i j
    have h := hstar i j
    cases i <;> cases j <;>
      simpa [Ueda.Cover.mixedDiscCenter, fixed, φ, c, U, mixedProvisionalCenters] using h
  · intro i j
    have h := hcenter i j
    cases i <;> cases j <;>
      simpa [Ueda.Cover.mixedDiscCenter, fixed, φ, c, U, mixedProvisionalCenters] using h

end
end Ueda.Extension
