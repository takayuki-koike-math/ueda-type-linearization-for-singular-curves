module

public import UedaTypeLinearization.CoverConstruction.SurfaceCollarCharts
public import UedaTypeLinearization.CoverConstruction.FiniteRegularCover

/-!
# Preserve branch origins under local selection and product shrinking

Round15: NEW, UNCOMPILED. All coordinate identities here concern actual chart
maps. The geometric `CollarAccessAt` input says only that the given point is
in the already displayed collar in adapted coordinates. It does not assume
a regular chart, an extension, a testing radius, or a finite cover.
The following CollarReadySingularPatches module derives this access condition
from the margin-rich singular construction. The final Round15 entry does not
accept collar access as an additional hypothesis.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction
namespace Ueda.Extension
noncomputable section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

namespace RegularProductChart
variable {C : Set X}

/-- Restrict a product box, preserving BOTH coordinate functions verbatim. -/
def restrictProduct (P : RegularProductChart C) (c : ℂ) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w)
    (hbox : ball c r ×ˢ ball (0 : ℂ) w ⊆ P.box) : RegularProductChart C where
  chart := P.chart
  baseCenter := c
  baseRadius := r
  fiberRadius := w
  base_pos := hr
  fiber_pos := hw
  product_target := hbox.trans P.product_target
  forward_holomorphic := P.forward_holomorphic.mono (fun _ hx => ⟨hx.1, hbox hx.2⟩)
  inverse_holomorphic := P.inverse_holomorphic.mono hbox
  zero_iff := fun x hx => P.zero_iff x ⟨hx.1, hbox hx.2⟩

theorem box_subset_of_same_chart_domain {P Q : RegularProductChart C}
    (hchart : Q.chart = P.chart) (hdom : Q.domain ⊆ P.domain) : Q.box ⊆ P.box := by
  intro z hz
  have h := (hdom (Q.inverse_mem_domain hz)).2
  change P.chart (Q.chart.symm z) ∈ P.box at h
  rw [← hchart, Q.chart.right_inv (Q.product_target hz)] at h
  exact h

/-- A product box around a center point can be placed in a specified OPEN
    neighborhood. The chart and its normal coordinate do not change. -/
theorem exists_inner_patch_in_open (P : RegularProductChart C)
    {x : X} (hx : x ∈ P.center) (G : Set X) (hG : IsOpen G) (hxG : x ∈ G) :
    ∃ Q : RegularProductChart C, Q.chart = P.chart ∧
      Q.domain ⊆ P.domain ∧ Q.domain ⊆ G ∧ x ∈ Q.innerPatch.center := by
  have hb : ((P.chart x).1, (0 : ℂ)) ∈ P.box :=
    ⟨hx.2.2.1, mem_ball_self P.fiber_pos⟩
  have hfix : P.chart.symm ((P.chart x).1, (0 : ℂ)) = x :=
    P.projection_fixes_center hx
  have hg : P.chart.symm ⁻¹' G ∈ 𝓝 ((P.chart x).1, (0 : ℂ)) := by
    apply (P.continuousAt_inverse_zero hx.2.2.1).preimage_mem_nhds
    rw [hfix]
    exact hG.mem_nhds hxG
  have hn : P.box ∩ P.chart.symm ⁻¹' G ∈ 𝓝 ((P.chart x).1, (0 : ℂ)) :=
    inter_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hb) hg
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨w, hw, hwW⟩ := Metric.mem_nhds_iff.mp hW
  have hsmall : ball (P.chart x).1 r ×ˢ ball (0 : ℂ) w ⊆
      P.box ∩ P.chart.symm ⁻¹' G :=
    fun _ hz => hUW ⟨hrU hz.1, hwW hz.2⟩
  let Q := P.restrictProduct (P.chart x).1 r w hr hw (fun _ hz => (hsmall hz).1)
  refine ⟨Q, rfl, (fun _ hz => ⟨hz.1, (hsmall hz.2).1⟩), ?_, ?_⟩
  · intro y hy
    have hyG := (hsmall hy.2).2
    change P.chart.symm (P.chart y) ∈ G at hyG
    rwa [P.chart.left_inv hy.1] at hyG
  · refine ⟨hx.1, hx.2.1, ?_⟩
    change P.chart x ∈ ball (P.chart x).1 (r / 4) ×ˢ ball (0 : ℂ) (w / 2)
    refine ⟨mem_ball_self (by positivity), ?_⟩
    rw [(P.zero_iff x hx.2).mpr hx.1]
    exact mem_ball_self (half_pos hw)

end RegularProductChart

namespace SingularBranchOrigin
variable {p : X} {s : X → ℂ} {C : Set X}
  {S : LocalSurfacePatch p s} {P Q : RegularProductChart C}

/-- Domain shrinking and horizontal recentering in Round13 retain the SAME
    map. The box inclusion follows from the actual inverse identities. -/
def restrictToSameChart (A : SingularBranchOrigin S P)
    (hchart : Q.chart = P.chart) (hdom : Q.domain ⊆ P.domain) :
    SingularBranchOrigin S Q where
  point := A.point
  branch := A.branch
  chart_eq := hchart.trans A.chart_eq
  box_subset := (RegularProductChart.box_subset_of_same_chart_domain hchart hdom).trans A.box_subset

end SingularBranchOrigin

namespace LocalSurfacePatch
variable {p : X} {s : X → ℂ}

/-- Exact coordinate access to the pre-existing closed collar. It is weaker
    than any regular-chart or testing-disc existence assertion. -/
def CollarAccessAt (S : LocalSurfacePatch p s) (x : X) : Prop :=
  x ∈ (centeredSurfaceChart p).source ∧
  S.toAdapted x ∈ closedRootCollar S.adaptedEquation
    S.collarInnerRadius S.outerRadius (S.preparation.fiberRadius / 2)

/-- Choose a product box on an existing lifted branch inside a prescribed
    open neighborhood. Local equations suffice; no zero-set assertion about
    the rest of the branch image is required. -/
theorem exists_branch_product_in_open (S : LocalSurfacePatch p s)
    {q : ℂ × ℂ} (B : TransverseInverseBranch S.adaptedEquation S.adaptedBox q)
    (C G : Set X) (hG : IsOpen G) (hqG : S.fromAdapted q ∈ G)
    (hzero : ∀ x ∈ G, s x = 0 ↔ x ∈ C) :
    ∃ P : RegularProductChart C, S.fromAdapted q ∈ P.innerPatch.center ∧
      P.domain ⊆ G ∧ Nonempty (SingularBranchOrigin S P) := by
  let H := S.branchChart B
  have hqV := B.source_subset B.center_mem_source
  have hsource : S.fromAdapted q ∈ H.source := by
    refine ⟨S.fromAdapted_mem_chart_source hqV, ?_⟩
    change S.toAdapted (S.fromAdapted q) ∈ B.source
    rw [S.toAdapted_fromAdapted hqV]
    exact B.center_mem_source
  have hvalue : H (S.fromAdapted q) = (q.1, (0 : ℂ)) := by
    change B.chart (S.toAdapted (S.fromAdapted q)) = _
    rw [S.toAdapted_fromAdapted hqV, B.chart_eq]
    exact Prod.ext rfl B.center_zero
  have htarget : (q.1, (0 : ℂ)) ∈ H.target := by
    simpa only [hvalue] using H.map_source hsource
  have hfix : H.symm (q.1, (0 : ℂ)) = S.fromAdapted q := by
    rw [← hvalue]
    exact H.left_inv hsource
  have hg : H.symm ⁻¹' G ∈ 𝓝 (q.1, (0 : ℂ)) := by
    apply (H.continuousOn_symm.continuousAt (H.open_target.mem_nhds htarget)).preimage_mem_nhds
    rw [hfix]
    exact hG.mem_nhds hqG
  have hn : H.target ∩ H.symm ⁻¹' G ∈ 𝓝 (q.1, (0 : ℂ)) :=
    inter_mem (H.open_target.mem_nhds htarget) hg
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨w, hw, hwW⟩ := Metric.mem_nhds_iff.mp hW
  have hsmall : ball q.1 r ×ˢ ball (0 : ℂ) w ⊆ H.target ∩ H.symm ⁻¹' G :=
    fun _ hz => hUW ⟨hrU hz.1, hwW hz.2⟩
  have hdomG : H.source ∩ H ⁻¹' (ball q.1 r ×ˢ ball (0 : ℂ) w) ⊆ G := by
    intro x hx
    have hh := (hsmall hx.2).2
    change H.symm (H x) ∈ G at hh
    rwa [H.left_inv hx.1] at hh
  have hnormal : ∀ x ∈ H.source, (H x).2 = s x := by
    intro x hx
    change (B.chart (S.toAdapted x)).2 = s x
    rw [B.chart_eq]
    change s (S.fromAdapted (S.toAdapted x)) = s x
    rw [S.fromAdapted_toAdapted hx.1]
  let P : RegularProductChart C := {
    chart := H
    baseCenter := q.1
    baseRadius := r
    fiberRadius := w
    base_pos := hr
    fiber_pos := hw
    product_target := fun _ hz => (hsmall hz).1
    forward_holomorphic := (S.branchChart_forward_holomorphic B).mono inter_subset_left
    inverse_holomorphic := (S.branchChart_inverse_holomorphic B).mono (fun _ hz => (hsmall hz).1)
    zero_iff := by
      intro x hx
      rw [hnormal x hx.1]
      exact hzero x (hdomG hx)
  }
  refine ⟨P, ?_, hdomG, ⟨⟨q, B, rfl, fun _ hz => (hsmall hz).1⟩⟩⟩
  refine ⟨(hzero _ hqG).mp B.center_zero, hsource, ?_⟩
  change H (S.fromAdapted q) ∈ ball q.1 (r / 4) ×ˢ ball (0 : ℂ) (w / 2)
  rw [hvalue]
  exact ⟨mem_ball_self (by positivity), mem_ball_self (half_pos hw)⟩

end LocalSurfacePatch

section Families
variable {J : Type*} [T2Space X] [Fintype J]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

/-- A regular chart either misses a singular center, or records its actual
    branch origin. This is a geometric compatibility property, NOT a new
    classical-background proposition. Its local constructors are proved here. -/
def RegularSingularCompatibility (F : FiniteSingularPatchFamily p s O)
    (P : RegularProductChart C) : Prop :=
  ∀ j, Disjoint P.center (F.patch j).center ∨ Nonempty (SingularBranchOrigin (F.patch j) P)

theorem RegularSingularCompatibility.of_same_chart_domain
    {F : FiniteSingularPatchFamily p s O} {P Q : RegularProductChart C}
    (hP : RegularSingularCompatibility F P) (hchart : Q.chart = P.chart)
    (hdom : Q.domain ⊆ P.domain) : RegularSingularCompatibility F Q := by
  intro j
  change Disjoint Q.center (F.patch j).center ∨
    Nonempty (SingularBranchOrigin (F.patch j) Q)
  have hcenter : Q.center ⊆ P.center := by
    intro x hx
    exact ⟨hx.1, hdom hx.2⟩
  have hcases : Disjoint P.center (F.patch j).center ∨
      Nonempty (SingularBranchOrigin (F.patch j) P) := hP j
  exact Or.elim hcases
    (fun hd => Or.inl (hd.mono_left hcenter))
    (fun hOrigin => Nonempty.elim hOrigin
      (fun A => Or.inr ⟨A.restrictToSameChart hchart hdom⟩))

theorem RegularSingularCompatibility.shrink
    {F : FiniteSingularPatchFamily p s O} {P : RegularProductChart C}
    (hP : RegularSingularCompatibility F P) (r w : ℝ)
    (hr : 0 < r) (hw : 0 < w) (hrP : r ≤ P.baseRadius) (hwP : w ≤ P.fiberRadius) :
    RegularSingularCompatibility F (P.shrink r w hr hw hrP hwP) :=
  hP.of_same_chart_domain rfl (P.shrink_domain_subset r w hr hw hrP hwP)

/-- Horizontal recentering from the old compact-cover proof is safe ONLY
    after its branch-origin evidence is explicitly transported. -/
theorem exists_compatible_inner_patch
    (F : FiniteSingularPatchFamily p s O) (P : RegularProductChart C)
    (hP : RegularSingularCompatibility F P) {x : X} (hx : x ∈ P.center) :
    ∃ Q : RegularProductChart C, x ∈ Q.innerPatch.center ∧ RegularSingularCompatibility F Q := by
  obtain ⟨Q, hchart, hdom, hQ⟩ := P.exists_inner_patch_containing hx
  exact ⟨Q, hQ, hP.of_same_chart_domain hchart hdom⟩

/-- Build an annular chart from the existing collar branches, keeping all
    other singular centers out by an ordinary finite open-neighborhood choice. -/
theorem exists_compatible_chart_at_collar_point
    (F : FiniteSingularPatchFamily p s O) (hO : ∀ j, IsOpen (O j))
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (j : J) {x : X} (hxj : x ∈ closure (F.patch j).domain)
    (haccess : (F.patch j).CollarAccessAt x) :
    ∃ P : RegularProductChart C, x ∈ P.innerPatch.center ∧ RegularSingularCompatibility F P := by
  classical
  let G : Set X := O j ∩ ⋂ k : {k : J // k ≠ j}, (closure (F.patch k.val).domain)ᶜ
  have hG : IsOpen G := (hO j).inter
    (isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl))
  have hxG : x ∈ G := by
    refine ⟨F.closure_subordinate j hxj, mem_iInter.mpr ?_⟩
    intro k hxk
    exact Set.disjoint_left.mp (F.separated_closures k.property) hxk hxj
  let q := (F.patch j).toAdapted x
  have hqx : (F.patch j).fromAdapted q = x :=
    (F.patch j).fromAdapted_toAdapted haccess.1
  obtain ⟨B, _hwidth⟩ := (F.patch j).branches q haccess.2
  obtain ⟨P, hxP, hPG, hOrigin⟩ := (F.patch j).exists_branch_product_in_open
    B C G hG (by simpa only [hqx] using hxG) (fun y hy => hzero j y hy.1)
  refine ⟨P, ?_, ?_⟩
  · rwa [hqx] at hxP
  · intro k
    by_cases hk : k = j
    · subst k
      exact Or.inr hOrigin
    · apply Or.inl
      apply Set.disjoint_left.mpr
      intro y hyP hyk
      have hyG := (hPG hyP.2).2
      exact (mem_iInter.mp hyG ⟨k, hk⟩) (subset_closure hyk.1)

/-- The away case uses any regular product chart, restricted INSIDE the
    complement of all closed singular domains. Its equation is unchanged. -/
theorem exists_compatible_chart_away_from_singular
    (F : FiniteSingularPatchFamily p s O) {x : X}
    (hxaway : ∀ j, x ∉ closure (F.patch j).domain)
    (P : RegularProductChart C) (hxP : x ∈ P.center) :
    ∃ Q : RegularProductChart C, x ∈ Q.innerPatch.center ∧ RegularSingularCompatibility F Q := by
  classical
  let G : Set X := ⋂ j, (closure (F.patch j).domain)ᶜ
  have hG : IsOpen G := isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl)
  have hxG : x ∈ G := mem_iInter.mpr hxaway
  obtain ⟨Q, _hchart, _hdom, hQG, hxQ⟩ := P.exists_inner_patch_in_open hxP G hG hxG
  refine ⟨Q, hxQ, ?_⟩
  intro j
  apply Or.inl
  apply Set.disjoint_left.mpr
  intro y hyQ hyj
  exact (mem_iInter.mp (hQG hyQ.2) j) (subset_closure hyj.1)

/-- The two kinds of local charts are selected, rather than a global
    compatible atlas being assumed. Collar access is an EXPLICIT geometric
    input at this intermediate level. CollarReadySingularPatches supplies it
    from the rich singular-domain construction before the final entry. -/
theorem exists_pointwise_compatible_regular_chart
    (F : FiniteSingularPatchFamily p s O) (hO : ∀ j, IsOpen (O j))
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (haccess : ∀ x ∈ F.outside C, ∀ j, x ∈ closure (F.patch j).domain →
      (F.patch j).CollarAccessAt x)
    (haway : ∀ x ∈ F.outside C, (∀ j, x ∉ closure (F.patch j).domain) →
      ∃ P : RegularProductChart C, x ∈ P.center) :
    ∀ x ∈ F.outside C, ∃ P : RegularProductChart C,
      x ∈ P.innerPatch.center ∧ RegularSingularCompatibility F P := by
  classical
  intro x hx
  by_cases hj : ∃ j, x ∈ closure (F.patch j).domain
  · obtain ⟨j, hxj⟩ := hj
    exact exists_compatible_chart_at_collar_point F hO hzero j hxj (haccess x hx j hxj)
  · have hnone : ∀ j, x ∉ closure (F.patch j).domain := by
      intro j hxj
      exact hj ⟨j, hxj⟩
    obtain ⟨P, hxP⟩ := haway x hx hnone
    exact exists_compatible_chart_away_from_singular F hnone P hxP

end Families
end
end Ueda.Extension
