module

public import UedaTypeLinearization.CoverConstruction.MixedCenterShrinking
public import UedaTypeLinearization.CoverConstruction.CompactTransverseTubes

/-!
# Simultaneous ambient separation, with singular domains and operators fixed

Round13: NEW, UNCOMPILED. The existence of the transverse widths and the
norm-one regular extensions are proved, not assumed. The visible havoid
premise is the geometric selection condition of the manuscript's two kinds
of regular centers: a provisional regular center missing a singular center
also avoids the closure of its ambient domain. Deriving this premise from
the actual annular/away choice is NOT declared finished in this module.
-/

@[expose] public section
open Set Metric
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X J K : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

namespace MixedCenterShrinking
variable {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}

def regularPatch (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (k : K) : RegularProductChart C :=
  (R k).shrink (A.centerRadius k) w (A.center_pos k) hw
    (A.center_lt_outer k).le (hwr k).le

def ambient (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).domain) (fun k => (A.regularPatch w hw hwr k).domain)

/-- Its definitionally correct center is used for the actual dependent-type
operator; the next lemma identifies it with the width-independent center. -/
def actualCenter (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) : J ⊕ K → Set X :=
  Sum.elim (fun j => (F.patch j).center) (fun k => (A.regularPatch w hw hwr k).center)

theorem actualCenter_eq (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    A.actualCenter w hw hwr i = A.center i := by
  cases i with
  | inl j => rfl
  | inr k => exact (A.regularPatch w hw hwr k).center_eq_image

theorem ambient_open (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    IsOpen (A.ambient w hw hwr i) := by
  cases i with
  | inl j => exact (F.patch j).domain_open
  | inr k => exact (A.regularPatch w hw hwr k).domain_open

theorem actualCenter_subset (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    A.actualCenter w hw hwr i ⊆ A.ambient w hw hwr i := by
  cases i with
  | inl j => exact fun _ hx => hx.1
  | inr k => exact inter_subset_right

theorem center_subset_ambient (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    A.center i ⊆ A.ambient w hw hwr i := by
  rw [← A.actualCenter_eq w hw hwr i]
  exact A.actualCenter_subset w hw hwr i

theorem actualCenter_eq_inter (A : MixedCenterShrinking F R)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (w : ℝ) (hw : 0 < w) (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    A.actualCenter w hw hwr i = C ∩ A.ambient w hw hwr i := by
  cases i with
  | inl j => exact hcenter j
  | inr k => rfl

/-- One actual operator for each member of the mixed cover. In the singular
case this is literally the PRE-EXISTING operator, not a new choice. -/
def extension (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    ↥(surfaceBoundedHolomorphicSections (A.actualCenter w hw hwr i)) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections (A.ambient w hw hwr i)) := by
  cases i with
  | inl j => exact (F.patch j).extension
  | inr k => exact (A.regularPatch w hw hwr k).extension

theorem norm_extension_le (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K) :
    ‖A.extension w hw hwr i‖ ≤ F.bound := by
  cases i with
  | inl j => exact F.norm_extension_le j
  | inr k => exact (A.regularPatch w hw hwr k).norm_extension_le_one.trans F.one_le_bound

theorem extension_restricts (A : MixedCenterShrinking F R) (w : ℝ) (hw : 0 < w)
    (hwr : ∀ k, w < (R k).fiberRadius) (i : J ⊕ K)
    (f : ↥(surfaceBoundedHolomorphicSections (A.actualCenter w hw hwr i)))
    (x : ↥(A.actualCenter w hw hwr i)) :
    (A.extension w hw hwr i f).val ⟨x.val, A.actualCenter_subset w hw hwr i x.property⟩ =
      f.val x := by
  cases i with
  | inl j => exact (F.patch j).restriction f x
  | inr k => exact (A.regularPatch w hw hwr k).extension_restricts f x

theorem regular_domain_in_closed_tube (A : MixedCenterShrinking F R)
    (w : ℝ) (hw : 0 < w) (hwr : ∀ k, w < (R k).fiberRadius) (k : K) :
    A.ambient w hw hwr (Sum.inr k) ⊆ (R k).chart.symm ''
      (closedBall (R k).baseCenter (A.centerRadius k) ×ˢ closedBall (0 : ℂ) w) := by
  change (A.regularPatch w hw hwr k).domain ⊆ _
  rw [(A.regularPatch w hw hwr k).domain_eq_image]
  exact image_mono (fun z hz => ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩)

theorem regular_domain_compact_closure (A : MixedCenterShrinking F R)
    (w : ℝ) (hw : 0 < w) (hwr : ∀ k, w < (R k).fiberRadius) (k : K) :
    IsCompact (closure (A.ambient w hw hwr (Sum.inr k))) ∧
      closure (A.ambient w hw hwr (Sum.inr k)) ⊆ (R k).domain :=
  (R k).shrink_domain_closure_compact (A.centerRadius k) w
    (A.center_pos k) hw (A.center_lt_outer k) (hwr k)

/-- Choose only widths. The star/center radii and singular patches stay fixed.
The mixed closed-obstacle condition is geometric INPUT, not a consequence
of mere disjointness of two open center sets. -/
theorem exists_ambient_width (A : MixedCenterShrinking F R)
    (havoid : ∀ k j, ¬((R k).intermediatePatch.center ∩ (F.patch j).center).Nonempty →
      Disjoint (R k).intermediatePatch.center (closure (F.patch j).domain)) :
    ∃ w : ℝ, ∃ hw : 0 < w, ∃ hwr : ∀ k, w < (R k).fiberRadius,
      ∀ i j, ¬(A.center i ∩ A.center j).Nonempty →
        Disjoint (A.ambient w hw hwr i) (A.ambient w hw hwr j) := by
  classical
  let Z : K → Set ℂ := fun k => closedBall (R k).baseCenter (A.centerRadius k)
  let ψ : K → ℂ × ℂ → X := fun k => (R k).chart.symm
  have hZ (k : K) : IsCompact (Z k) := isCompact_closedBall _ _
  have hψ (k : K) (z : ℂ) (hz : z ∈ Z k) : ContinuousAt (ψ k) (z, 0) :=
    (R k).continuousAt_inverse_zero (closedBall_subset_ball (A.center_lt_outer k) hz)
  let sep : K → K → Prop := fun k l =>
    ¬((R k).intermediatePatch.center ∩ (R l).intermediatePatch.center).Nonempty
  have hsep : ∀ k l, sep k l → Disjoint ((fun z => ψ k (z,0)) '' Z k)
      ((fun z => ψ l (z,0)) '' Z l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro x hxk hxl
    exact hkl ⟨x, (A.compact_zero_disc k).2 hxk, (A.compact_zero_disc l).2 hxl⟩
  let avoid : K → J → Prop := fun k j =>
    ¬((R k).intermediatePatch.center ∩ (F.patch j).center).Nonempty
  have hav : ∀ k j, avoid k j → Disjoint ((fun z => ψ k (z,0)) '' Z k)
      (closure (F.patch j).domain) := by
    intro k j hkj
    exact (havoid k j hkj).mono_left (A.compact_zero_disc k).2
  obtain ⟨cap, hcap, hcapR⟩ := Ueda.Cover.exists_common_positive_width
    (fun k => (R k).fiberRadius) (fun k => (R k).fiber_pos)
  obtain ⟨u, hu, hucap, hud⟩ := Ueda.Cover.exists_finite_disjoint_closed_tubes
    Z hZ ψ hψ sep hsep cap hcap
  obtain ⟨v, hv, hvcap, hvd⟩ := Ueda.Cover.exists_finite_tubes_avoiding_fixed_closed
    Z hZ ψ hψ (fun j => closure (F.patch j).domain) (fun _ => isClosed_closure)
    avoid hav cap hcap
  let w := min u v
  have hw : 0 < w := lt_min hu hv
  have hwr (k : K) : w < (R k).fiberRadius :=
    ((min_le_left u v).trans_lt hucap).trans (hcapR k)
  have hwu : w ≤ u := min_le_left _ _
  have hwv : w ≤ v := min_le_right _ _
  refine ⟨w, hw, hwr, ?_⟩
  intro i j hij
  have hp : ¬(mixedProvisionalCenters F R i ∩ mixedProvisionalCenters F R j).Nonempty :=
    fun h => hij ((A.center_nonempty_iff i j).mpr h)
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          by_cases heq : i = j
          · subst j
            exact (hp ⟨p i, (F.patch i).center_mem_center, (F.patch i).center_mem_center⟩).elim
          · exact F.disjoint_domains heq
      | inr k =>
          have hki : avoid k i := by
            intro h
            rcases h with ⟨x, hxk, hxi⟩
            exact hp ⟨x, hxi, hxk⟩
          have hsmall : A.ambient w hw hwr (Sum.inr k) ⊆
              ψ k '' (Z k ×ˢ closedBall (0 : ℂ) v) :=
            (A.regular_domain_in_closed_tube w hw hwr k).trans
              (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hwv)))
          exact ((hvd k i hki).mono hsmall subset_closure).symm
  | inr k =>
      cases j with
      | inl j =>
          have hsmall : A.ambient w hw hwr (Sum.inr k) ⊆
              ψ k '' (Z k ×ˢ closedBall (0 : ℂ) v) :=
            (A.regular_domain_in_closed_tube w hw hwr k).trans
              (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hwv)))
          exact (hvd k j hp).mono hsmall subset_closure
      | inr l =>
          apply (hud k l hp).mono
          · exact (A.regular_domain_in_closed_tube w hw hwr k).trans
              (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hwu)))
          · exact (A.regular_domain_in_closed_tube w hw hwr l).trans
              (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hwu)))

end MixedCenterShrinking

/-- OUTPUT certificate for the assembled mixed neighborhoods. The operator
and retraction are defined from its product charts, rather than stored as
unproved existence premises. No full PreparedCover is claimed here. -/
structure MixedAmbientCover (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C) where
  shrinking : MixedCenterShrinking F R
  width : ℝ
  width_pos : 0 < width
  width_lt : ∀ k, width < (R k).fiberRadius
  singular_center_eq : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain
  star_covers : C ⊆ ⋃ i, shrinking.star i
  empty_separated : ∀ i j, ¬(shrinking.center i ∩ shrinking.center j).Nonempty →
    Disjoint (shrinking.ambient width width_pos width_lt i)
      (shrinking.ambient width width_pos width_lt j)

namespace MixedAmbientCover
variable {F : FiniteSingularPatchFamily p s O} {R : K → RegularProductChart C}

def domain (M : MixedAmbientCover F R) := M.shrinking.ambient M.width M.width_pos M.width_lt

def center (M : MixedAmbientCover F R) := M.shrinking.actualCenter M.width M.width_pos M.width_lt

def extension (M : MixedAmbientCover F R) (i : J ⊕ K) :
    ↥(surfaceBoundedHolomorphicSections (M.center i)) →L[ℂ]
      ↥(surfaceBoundedHolomorphicSections (M.domain i)) :=
  M.shrinking.extension M.width M.width_pos M.width_lt i

theorem center_eq_inter (M : MixedAmbientCover F R) (i : J ⊕ K) :
    M.center i = C ∩ M.domain i :=
  M.shrinking.actualCenter_eq_inter M.singular_center_eq M.width M.width_pos M.width_lt i

theorem domain_open (M : MixedAmbientCover F R) (i : J ⊕ K) : IsOpen (M.domain i) :=
  M.shrinking.ambient_open M.width M.width_pos M.width_lt i

theorem norm_extension_le (M : MixedAmbientCover F R) (i : J ⊕ K) :
    ‖M.extension i‖ ≤ F.bound :=
  M.shrinking.norm_extension_le M.width M.width_pos M.width_lt i

theorem extension_restricts (M : MixedAmbientCover F R) (i : J ⊕ K)
    (f : ↥(surfaceBoundedHolomorphicSections (M.center i))) (x : ↥(M.center i)) :
    (M.extension i f).val ⟨x.val, M.shrinking.actualCenter_subset M.width M.width_pos M.width_lt i x.property⟩
      = f.val x :=
  M.shrinking.extension_restricts M.width M.width_pos M.width_lt i f x

theorem ambient_covers (M : MixedAmbientCover F R) : C ⊆ ⋃ i, M.domain i := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (M.star_covers hx)
  exact mem_iUnion.mpr ⟨i, M.shrinking.center_subset_ambient M.width M.width_pos M.width_lt i
    (M.shrinking.star_subset_center i hi)⟩

theorem ambient_nonempty_iff (M : MixedAmbientCover F R) (i j : J ⊕ K) :
    (M.domain i ∩ M.domain j).Nonempty ↔ (M.center i ∩ M.center j).Nonempty := by
  have h := Ueda.Cover.ambient_intersection_nonempty_iff M.shrinking.center M.domain
    (M.shrinking.center_subset_ambient M.width M.width_pos M.width_lt) M.empty_separated i j
  simpa only [center, M.shrinking.actualCenter_eq] using h

theorem star_nonempty_iff (M : MixedAmbientCover F R) (i j : J ⊕ K) :
    (M.shrinking.star i ∩ M.shrinking.star j).Nonempty ↔ (M.center i ∩ M.center j).Nonempty := by
  change _ ↔ ((M.shrinking.actualCenter M.width M.width_pos M.width_lt i) ∩
    (M.shrinking.actualCenter M.width M.width_pos M.width_lt j)).Nonempty
  rw [M.shrinking.actualCenter_eq M.width M.width_pos M.width_lt i,
    M.shrinking.actualCenter_eq M.width M.width_pos M.width_lt j]
  exact (M.shrinking.star_nonempty_iff i j).trans (M.shrinking.center_nonempty_iff i j).symm

theorem singular_domain_unchanged (M : MixedAmbientCover F R) (j : J) :
    M.domain (Sum.inl j) = (F.patch j).domain := rfl

theorem singular_extension_unchanged (M : MixedAmbientCover F R) (j : J) :
    M.extension (Sum.inl j) = (F.patch j).extension := rfl

/-- Compact zero-section intersection for a regular target. -/
def regularTestingCenter (M : MixedAmbientCover F R) (j k : K) : Set X :=
  closure (M.shrinking.center (Sum.inr j)) ∩ closure (M.shrinking.star (Sum.inr k))

/-- Condition-IV tube inclusion for REGULAR TARGETS, after fixing all domains
and operators. Singular targets require the separate compatible collar choice. -/
theorem exists_regular_target_testing_radius (M : MixedAmbientCover F R) :
    ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.collarWidth ∧
      ∀ (j k : K) (x : X), x ∈ M.regularTestingCenter j k →
        ∀ w ∈ closedBall (0 : ℂ) η,
          (R j).chart.symm (((R j).chart x).1, w) ∈ M.domain (Sum.inr k) := by
  let T : K × K → Set X := fun q => M.regularTestingCenter q.1 q.2
  let ψ : K × K → X × ℂ → X := fun q z =>
    (R q.1).chart.symm (((R q.1).chart z.1).1, z.2)
  have hT (q : K × K) : IsCompact (T q) :=
    (M.shrinking.center_closure_subset_provisional q.1).2.of_isClosed_subset
      (isClosed_closure.inter isClosed_closure) inter_subset_left
  have hsource (q : K × K) (x : X) (hx : x ∈ T q) : x ∈ (R q.1).center :=
    (R q.1).intermediate_center_subset
      ((M.shrinking.center_closure_subset_provisional q.1).1 hx.1)
  have hψ (q : K × K) (x : X) (hx : x ∈ T q) : ContinuousAt (ψ q) (x, 0) := by
    have hxP := hsource q x hx
    have hc : ContinuousAt (R q.1).chart x :=
      (R q.1).chart.continuousOn.continuousAt
        ((R q.1).chart.open_source.mem_nhds hxP.2.1)
    change ContinuousAt
      (fun z : X × ℂ => (R q.1).chart.symm (((R q.1).chart z.1).1, z.2)) (x, 0)
    exact ((R q.1).continuousAt_inverse_zero hxP.2.2.1).comp₂
      (g := fun z : X × ℂ => ((R q.1).chart z.1).1)
      (h := fun z : X × ℂ => z.2)
      ((hc.comp continuousAt_fst).fst) continuousAt_snd
  have hzero (q : K × K) (x : X) (hx : x ∈ T q) : ψ q (x, 0) ∈ M.domain (Sum.inr q.2) := by
    have hfix : ψ q (x, 0) = x := (R q.1).projection_fixes_center (hsource q x hx)
    rw [hfix]
    exact M.shrinking.center_subset_ambient M.width M.width_pos M.width_lt _
      ((M.shrinking.star_closure_subset_center q.2).1 hx.2)
  let cap := min M.width F.collarWidth
  have hcap : 0 < cap := lt_min M.width_pos F.collarWidth_pos
  obtain ⟨η, hη, hηcap, hmap⟩ := Ueda.Cover.exists_finite_closed_transverse_tubes
    T hT ψ hψ (fun q => M.domain (Sum.inr q.2))
    (fun q => M.domain_open _) hzero (fun _ => cap) (fun _ => hcap)
  -- The index type may be empty, so cap must be imposed independently too.
  let η' := min η (cap / 2)
  have hsmall : η' ≤ η := min_le_left _ _
  have hc : η' < cap := (min_le_right _ _).trans_lt (half_lt_self hcap)
  refine ⟨η', lt_min hη (half_pos hcap), hc.trans_le (min_le_left _ _),
    hc.trans_le (min_le_right _ _), ?_⟩
  intro j k x hx w hw
  have hpoint : (x, w) ∈ T (j, k) ×ˢ closedBall (0 : ℂ) η :=
    ⟨hx, closedBall_subset_closedBall hsmall hw⟩
  exact hmap (j, k) hpoint

end MixedAmbientCover

/-- Mixed cover from given local charts and the explicit closure-avoidance
selection condition. All shrinking radii, ambient widths and actual regular
extensions are constructed. This is not a theorem from only abstract reduced
curve hypotheses; the havoid and local-chart supply remain visible. -/
theorem exists_mixedAmbientCover (F : FiniteSingularPatchFamily p s O)
    (R : K → RegularProductChart C)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (hcover : C ⊆ ⋃ i, mixedInnerCenters F R i)
    (havoid : ∀ k j, ¬((R k).intermediatePatch.center ∩ (F.patch j).center).Nonempty →
      Disjoint (R k).intermediatePatch.center (closure (F.patch j).domain)) :
    Nonempty (MixedAmbientCover F R) := by
  obtain ⟨A⟩ := exists_mixedCenterShrinking F R
  obtain ⟨w, hw, hwr, hsep⟩ := A.exists_ambient_width havoid
  exact ⟨⟨A, w, hw, hwr, hcenter, A.star_covers_of_inner_cover hcover, hsep⟩⟩

/-- Local geometric selection condition. This is NOT classified as classical
background: it must be supplied by the annular/away chart choice in §5.1.2. -/
def RegularCenterAvoidance (F : FiniteSingularPatchFamily p s O)
    (P : RegularProductChart C) : Prop :=
  ∀ j, ¬(P.intermediatePatch.center ∩ (F.patch j).center).Nonempty →
    Disjoint P.intermediatePatch.center (closure (F.patch j).domain)

/-- From POINTWISE admissible regular models, select a finite inner cover and
assemble its intersection-compatible ambient cover. Neither a finite cover
nor the extension operators nor the shrinking radii occur among the inputs.
The missing local geometric selection is visible as hlocal. -/
theorem exists_finite_mixedAmbientCover_of_local_regular_models
    (F : FiniteSingularPatchFamily p s O) (hC : IsCompact C)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (hlocal : ∀ x ∈ F.outside C, ∃ P : RegularProductChart C,
      x ∈ P.innerPatch.center ∧ RegularCenterAvoidance F P) :
    ∃ t : Finset {P : RegularProductChart C // RegularCenterAvoidance F P},
      Nonempty (MixedAmbientCover F (fun k : ↥t => k.val.val)) := by
  classical
  let I := {P : RegularProductChart C // RegularCenterAvoidance F P}
  have hcov : F.outside C ⊆ ⋃ q : I, q.val.innerPatch.domain := by
    intro x hx
    obtain ⟨P, hPx, hPa⟩ := hlocal x hx
    exact mem_iUnion.mpr ⟨⟨P,hPa⟩, hPx.2⟩
  obtain ⟨t, ht⟩ := (F.outside_compact hC).elim_finite_subcover
    (fun q : I => q.val.innerPatch.domain) (fun q => q.val.innerPatch.domain_open) hcov
  let R : ↥t → RegularProductChart C := fun q => q.val.val
  have hcover : C ⊆ ⋃ i, mixedInnerCenters F R i := by
    intro x hx
    rcases F.covered_by_inner_and_outside C hx with hsing | hreg
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hsing
      apply mem_iUnion.mpr
      refine ⟨Sum.inl j, ?_⟩
      change x ∈ (F.patch j).center
      rw [hcenter j]
      exact ⟨hx, (F.patch j).innerDomain_subset hj⟩
    · obtain ⟨q,hq⟩ := mem_iUnion.mp (ht hreg)
      obtain ⟨hqt,hxq⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨Sum.inr (⟨q,hqt⟩ : ↥t), hx, hxq⟩
  exact ⟨t, exists_mixedAmbientCover F R hcenter hcover (fun k => k.val.property)⟩

/-- Relative openness of the regular center reduces the mixed avoidance
condition to the boundary-trace property of the fixed singular domain.
This is proved here; the boundary-trace property itself is still a separate
geometric obligation on the chosen singular patches. -/
theorem regularCenterAvoidance_of_boundary_trace
    (F : FiniteSingularPatchFamily p s O)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (htrace : ∀ j, C ∩ closure (F.patch j).domain ⊆ closure (F.patch j).center)
    (P : RegularProductChart C) : RegularCenterAvoidance F P := by
  intro j hempty
  have hsub : (F.patch j).center ⊆ (P.intermediatePatch.domain)ᶜ := by
    intro x hx hxP
    have hxC : x ∈ C := by rw [hcenter j] at hx; exact hx.1
    exact hempty ⟨x, ⟨hxC,hxP⟩, hx⟩
  have hcl : closure (F.patch j).center ⊆ (P.intermediatePatch.domain)ᶜ :=
    closure_minimal hsub P.intermediatePatch.domain_open.isClosed_compl
  apply Set.disjoint_left.mpr
  intro x hx hxcl
  exact hcl (htrace j ⟨hx.1,hxcl⟩) hx.2

/-- Top-down geometric endpoint with pointwise regular coordinate input.
A finite cover, witness-preserving centers, ambient empty-pair separation,
and the actual mixed operators are outputs. htrace is NOT hidden in a
classical-background record: its proof for the singular model remains due. -/
theorem exists_finite_mixedAmbientCover_of_boundary_trace
    (F : FiniteSingularPatchFamily p s O) (hC : IsCompact C)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (htrace : ∀ j, C ∩ closure (F.patch j).domain ⊆ closure (F.patch j).center)
    (hlocal : ∀ x ∈ F.outside C, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ t : Finset (RegularProductChart C),
      Nonempty (MixedAmbientCover F (fun k : ↥t => k.val)) := by
  classical
  obtain ⟨t, _, ht⟩ := exists_finite_regular_cover_completing_singular F C hC hcenter hlocal
  let R : ↥t → RegularProductChart C := fun q => q.val
  have hcover : C ⊆ ⋃ i, mixedInnerCenters F R i := by
    intro x hx
    rcases ht hx with hs | hr
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
      exact mem_iUnion.mpr ⟨Sum.inl j,hj⟩
    · obtain ⟨P,hP⟩ := mem_iUnion.mp hr
      obtain ⟨hPt,hxP⟩ := mem_iUnion.mp hP
      exact mem_iUnion.mpr ⟨Sum.inr (⟨P,hPt⟩ : ↥t),hxP⟩
  refine ⟨t, exists_mixedAmbientCover F R hcenter hcover ?_⟩
  intro k
  exact regularCenterAvoidance_of_boundary_trace F hcenter htrace (R k)

end
end Ueda.Extension
