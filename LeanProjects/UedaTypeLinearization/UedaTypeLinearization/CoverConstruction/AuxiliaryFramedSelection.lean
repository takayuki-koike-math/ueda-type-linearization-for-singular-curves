module

public import UedaTypeLinearization.CoverConstruction.PrescribedEquationCharts
public import UedaTypeLinearization.CoverConstruction.AdaptedCoverBridge

/-!
# Select a finite mixed cover without losing the auxiliary generator labels

Round16: NEW, UNVERIFIED. All shrinking, separation and testing results from
Round15 are reused. This module retains BOTH an auxiliary index and the
actual equality normalCoordinate = prescribed equation on its whole domain.
At any singular center it meets, a regular chart uses the SAME auxiliary
index as that singular chart, not merely some isomorphic frame.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff Manifold
namespace Ueda.Extension
noncomputable section
variable {X J Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {p : J → X} {s : J → X → ℂ} {O : J → Set X} {C : Set X}

/-- Decorations selected WITH the actual product chart, not attached after
compactness has forgotten its equation or singular branch of origin. -/
structure AuxiliaryRegularChart (F : FiniteSingularPatchFamily p s O)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ) (C : Set X) where
  product : RegularProductChart C
  index : Λ
  subordinate : product.domain ⊆ U index
  equation : EqOn product.normalCoordinate (σ index) product.domain
  matched_origin : ∀ j, Disjoint product.center (F.patch j).center ∨
    (index = κ j ∧ Nonempty (SingularBranchOrigin (F.patch j) product))

namespace AuxiliaryRegularChart
variable {F : FiniteSingularPatchFamily p s O}
  {U : Λ → Set X} {σ : Λ → X → ℂ} {κ : J → Λ}

theorem compatible (A : AuxiliaryRegularChart F U σ κ C) :
    RegularSingularCompatibility F A.product := by
  intro j
  rcases A.matched_origin j with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Recenter or shrink without changing the coordinate map. -/
def restrict (A : AuxiliaryRegularChart F U σ κ C)
    (Q : RegularProductChart C) (hchart : Q.chart = A.product.chart)
    (hdom : Q.domain ⊆ A.product.domain) : AuxiliaryRegularChart F U σ κ C where
  product := Q
  index := A.index
  subordinate := hdom.trans A.subordinate
  equation := by
    intro x hx
    change (Q.chart x).2 = σ A.index x
    rw [hchart]
    exact A.equation (hdom hx)
  matched_origin := by
    intro j
    rcases A.matched_origin j with h | ⟨hindex, hOrigin⟩
    · have hcenter : Q.center ⊆ A.product.center := by
        intro x hx
        exact ⟨hx.1, hdom hx.2⟩
      exact Or.inl (h.mono_left hcenter)
    · exact Or.inr ⟨hindex, Nonempty.elim hOrigin
        (fun B => ⟨B.restrictToSameChart hchart hdom⟩)⟩

theorem index_eq_of_center_intersection (A : AuxiliaryRegularChart F U σ κ C)
    (j : J) (h : (A.product.center ∩ (F.patch j).center).Nonempty) : A.index = κ j := by
  rcases A.matched_origin j with hd | hmatch
  · obtain ⟨x, hx, hy⟩ := h
    exact False.elim (Set.disjoint_left.mp hd hx hy)
  · exact hmatch.1

end AuxiliaryRegularChart

/-- Collar charts keep the original singular equation and its auxiliary
label. The old branch is reused and all other singular centers are excluded. -/
theorem exists_auxiliary_chart_at_collar_point
    (F : FiniteSingularPatchFamily p s O) (hO : ∀ j, IsOpen (O j))
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ)
    (hOU : ∀ j, O j ⊆ U (κ j))
    (hsσ : ∀ j, EqOn (s j) (σ (κ j)) (O j))
    (j : J) {x : X} (hxj : x ∈ closure (F.patch j).domain)
    (haccess : (F.patch j).CollarAccessAt x) :
    ∃ A : AuxiliaryRegularChart F U σ κ C, x ∈ A.product.innerPatch.center := by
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
  have hnormal : EqOn P.normalCoordinate (σ (κ j)) P.domain := by
    intro y hy
    have hEq : P.normalCoordinate y = s j y :=
      Nonempty.elim hOrigin (fun A => A.normal_coordinate hy)
    exact hEq.trans (hsσ j (hPG hy).1)
  let A : AuxiliaryRegularChart F U σ κ C := {
    product := P
    index := κ j
    subordinate := fun _ hy => hOU j (hPG hy).1
    equation := hnormal
    matched_origin := by
      intro k
      by_cases hk : k = j
      · subst k
        exact Or.inr ⟨rfl, hOrigin⟩
      · apply Or.inl
        apply Set.disjoint_left.mpr
        intro y hyP hyk
        exact (mem_iInter.mp (hPG hyP.2).2 ⟨k, hk⟩) (subset_closure hyk.1)
  }
  refine ⟨A, ?_⟩
  change x ∈ P.innerPatch.center
  rwa [hqx] at hxP

/-- Away from singular neighborhoods, construct a prescribed-equation
chart by the old inverse theorem, then restrict INSIDE the complement.
No new local-chart existence assertion is silently added. -/
theorem exists_auxiliary_chart_away
    (F : FiniteSingularPatchFamily p s O)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ)
    (hzero : ∀ a, ∀ y ∈ U a, σ a y = 0 ↔ y ∈ C)
    {x : X} (hx : x ∈ C) (hxaway : ∀ j, x ∉ closure (F.patch j).domain)
    (D : PrescribedRegularEquation U σ x) :
    ∃ A : AuxiliaryRegularChart F U σ κ C, x ∈ A.product.innerPatch.center := by
  classical
  obtain ⟨P, hxP, hPU, hEq⟩ := D.exists_productChart C hzero hx
  let G : Set X := ⋂ j, (closure (F.patch j).domain)ᶜ
  have hG : IsOpen G := isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl)
  have hxG : x ∈ G := mem_iInter.mpr hxaway
  obtain ⟨Q, hchart, hdom, hQG, hxQ⟩ := P.exists_inner_patch_in_open hxP G hG hxG
  refine ⟨{
    product := Q
    index := D.index
    subordinate := hdom.trans hPU
    equation := ?_
    matched_origin := ?_
  }, hxQ⟩
  · intro y hy
    change (Q.chart y).2 = σ D.index y
    rw [hchart]
    exact hEq (hdom hy)
  · intro j
    apply Or.inl
    apply Set.disjoint_left.mpr
    intro y hyQ hyj
    exact (mem_iInter.mp (hQG hyQ.2) j) (subset_closure hyj.1)

/-- Compactness selects decorated charts; domains, operators, center/star
shrinking and the common testing radius are all constructed afterwards. -/
theorem exists_finite_auxiliary_mixedCover
    (F : TracedSingularPatchFamily p s O) (hC : IsCompact C)
    (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ)
    (hlocal : ∀ x ∈ F.family.outside C,
      ∃ A : AuxiliaryRegularChart F.family U σ κ C, x ∈ A.product.innerPatch.center) :
    ∃ t : Finset (AuxiliaryRegularChart F.family U σ κ C),
      ∃ M : MixedAmbientCover F.family (fun k : ↥t => k.val.product),
        ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.family.collarWidth ∧
          ∀ (j : ↥t) (i : J ⊕ ↥t) (x : X),
            x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
            ∀ w ∈ closedBall (0 : ℂ) η,
              j.val.product.chart.symm ((j.val.product.chart x).1, w) ∈
                M.domain (Sum.inr j) ∩ M.domain i := by
  classical
  let A := AuxiliaryRegularChart F.family U σ κ C
  have hcov : F.family.outside C ⊆ ⋃ a : A, a.product.innerPatch.domain := by
    intro x hx
    obtain ⟨a, ha⟩ := hlocal x hx
    exact mem_iUnion.mpr ⟨a, ha.2⟩
  obtain ⟨t, ht⟩ := (F.family.outside_compact hC).elim_finite_subcover
    (fun a : A => a.product.innerPatch.domain)
    (fun a => a.product.innerPatch.domain_open) hcov
  let R : ↥t → RegularProductChart C := fun k => k.val.product
  obtain ⟨hcenter, htrace⟩ := F.center_and_trace C hzero
  have hcover : C ⊆ ⋃ i, mixedInnerCenters F.family R i := by
    intro x hx
    rcases F.family.covered_by_inner_and_outside C hx with hsing | hreg
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hsing
      apply mem_iUnion.mpr
      refine ⟨Sum.inl j, ?_⟩
      change x ∈ (F.family.patch j).center
      rw [hcenter j]
      exact ⟨hx, (F.family.patch j).innerDomain_subset hj⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hreg)
      obtain ⟨hat, hxa⟩ := mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨Sum.inr (⟨a, hat⟩ : ↥t), hx, hxa⟩
  obtain ⟨M⟩ := exists_mixedAmbientCover F.family R hcenter hcover
    (fun k => regularCenterAvoidance_of_boundary_trace F.family hcenter htrace (R k))
  exact ⟨t, M, M.exists_common_testing_on_center_star (fun k => k.val.compatible)⟩

/-- The collar/away split supplies the decorated local input, rather than
assuming a decorated finite cover. The unresolved regular-locus input is
explicitly the coordinate/analytic/derivative data of PrescribedRegularEquation. -/
theorem CollarReadyTracedFamily.exists_auxiliary_mixedCover
    (F : CollarReadyTracedFamily p s O) (hO : ∀ j, IsOpen (O j))
    (hC : IsCompact C) (hzero : ∀ j, ∀ x ∈ O j, s j x = 0 ↔ x ∈ C)
    (U : Λ → Set X) (σ : Λ → X → ℂ) (κ : J → Λ)
    (hOU : ∀ j, O j ⊆ U (κ j)) (hsσ : ∀ j, EqOn (s j) (σ (κ j)) (O j))
    (hUzero : ∀ a, ∀ y ∈ U a, σ a y = 0 ↔ y ∈ C)
    (hregular : ∀ x ∈ C \ Set.range p, Nonempty (PrescribedRegularEquation U σ x)) :
    ∃ t : Finset (AuxiliaryRegularChart F.traced.family U σ κ C),
      ∃ M : MixedAmbientCover F.traced.family (fun k : ↥t => k.val.product),
        ∃ η : ℝ, 0 < η ∧ η < M.width ∧ η < F.traced.family.collarWidth ∧
          ∀ (j : ↥t) (i : J ⊕ ↥t) (x : X),
            x ∈ M.center (Sum.inr j) ∩ M.shrinking.star i →
            ∀ w ∈ closedBall (0 : ℂ) η,
              j.val.product.chart.symm ((j.val.product.chart x).1, w) ∈
                M.domain (Sum.inr j) ∩ M.domain i := by
  classical
  apply exists_finite_auxiliary_mixedCover F.traced hC hzero U σ κ
  intro x hx
  by_cases hj : ∃ j, x ∈ closure (F.traced.family.patch j).domain
  · obtain ⟨j, hxj⟩ := hj
    exact exists_auxiliary_chart_at_collar_point F.traced.family hO hzero U σ κ hOU hsσ
      j hxj (F.outside_access C hzero x hx j hxj)
  · have hnone : ∀ j, x ∉ closure (F.traced.family.patch j).domain :=
      fun j hxj => hj ⟨j, hxj⟩
    have hxoff : x ∈ C \ Set.range p := by
      refine ⟨hx.1, ?_⟩
      intro hrange
      exact Set.disjoint_left.mp (F.traced.family.outside_avoids_centers C) hx hrange
    obtain ⟨D⟩ := hregular x hxoff
    exact exists_auxiliary_chart_away F.traced.family U σ κ hUzero hx.1 hnone D

end
end Ueda.Extension
