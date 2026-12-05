module

public import UedaTypeLinearization.CoverConstruction.RegularProductExtension
public import UedaTypeLinearization.CoverConstruction.FiniteSingularPatches
public import UedaTypeLinearization.CoverConstruction.IntersectionWitnesses

/-!
# Inner regular product charts and a finite cover of the compact remainder

Round13: NEW, uncompiled. Local REGULAR product charts, with the prescribed
center, are explicit geometric inputs. We do not assume a finite cover,
star/intermediate intersection preservation, or any extension operator.
Existing singular patches are never shrunk or reconstructed.
-/

@[expose] public section
open Set Metric Filter
open scoped Topology ContDiff Manifold BoundedContinuousFunction

namespace Ueda.Extension
noncomputable section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]

namespace RegularProductChart
variable {C : Set X}

/-- Fourfold horizontal margin; twofold vertical margin. -/
def innerPatch (P : RegularProductChart C) : RegularProductChart C :=
  P.shrink (P.baseRadius / 4) (P.fiberRadius / 2)
    (div_pos P.base_pos (by norm_num)) (half_pos P.fiber_pos)
    (by linarith [P.base_pos]) (half_lt_self P.fiber_pos).le

/-- Provisional center used before the witness-preserving shrinking. -/
def intermediatePatch (P : RegularProductChart C) : RegularProductChart C :=
  P.shrink (P.baseRadius / 2) (P.fiberRadius / 2)
    (half_pos P.base_pos) (half_pos P.fiber_pos)
    (half_lt_self P.base_pos).le (half_lt_self P.fiber_pos).le

theorem inner_center_eq (P : RegularProductChart C) :
    P.innerPatch.center = P.zeroSection '' ball P.baseCenter (P.baseRadius / 4) :=
  P.innerPatch.center_eq_image

theorem intermediate_center_eq (P : RegularProductChart C) :
    P.intermediatePatch.center = P.zeroSection '' ball P.baseCenter (P.baseRadius / 2) :=
  P.intermediatePatch.center_eq_image

theorem intermediate_center_subset (P : RegularProductChart C) :
    P.intermediatePatch.center ⊆ P.center := by
  rw [P.intermediate_center_eq, P.center_eq_image]
  exact image_mono (ball_subset_ball (half_lt_self P.base_pos).le)

theorem inner_subset_intermediate (P : RegularProductChart C) :
    P.innerPatch.center ⊆ P.intermediatePatch.center := by
  rw [P.inner_center_eq, P.intermediate_center_eq]
  exact image_mono (ball_subset_ball (by linarith [P.base_pos]))

/-- Recenter the horizontal coordinate, preserving the SAME chart and its
normal coordinate. This yields a small inner patch containing the given point. -/
theorem exists_inner_patch_containing (P : RegularProductChart C)
    {x : X} (hx : x ∈ P.center) :
    ∃ Q : RegularProductChart C, Q.chart = P.chart ∧
      Q.domain ⊆ P.domain ∧ x ∈ Q.innerPatch.center := by
  have hxbase : (P.chart x).1 ∈ ball P.baseCenter P.baseRadius := hx.2.2.1
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hxbase)
  let Q : RegularProductChart C := {
    chart := P.chart
    baseCenter := (P.chart x).1
    baseRadius := r
    fiberRadius := P.fiberRadius
    base_pos := hr
    fiber_pos := P.fiber_pos
    product_target := fun _ hz => P.product_target ⟨hrsub hz.1, hz.2⟩
    forward_holomorphic := P.forward_holomorphic.mono
      (fun _ hz => ⟨hz.1, hrsub hz.2.1, hz.2.2⟩)
    inverse_holomorphic := P.inverse_holomorphic.mono
      (fun _ hz => ⟨hrsub hz.1, hz.2⟩)
    zero_iff := fun z hz => P.zero_iff z ⟨hz.1, hrsub hz.2.1, hz.2.2⟩
  }
  refine ⟨Q, rfl, (fun _ hz => ⟨hz.1, hrsub hz.2.1, hz.2.2⟩), hx.1, hx.2.1, ?_⟩
  change P.chart x ∈ ball (P.chart x).1 (r / 4) ×ˢ ball (0 : ℂ) (P.fiberRadius / 2)
  refine ⟨mem_ball_self (by positivity), ?_⟩
  rw [(P.zero_iff x hx.2).mpr hx.1]
  exact mem_ball_self (half_pos P.fiber_pos)

theorem inner_domain_compact_closure [T2Space X] (P : RegularProductChart C) :
    IsCompact (closure P.innerPatch.domain) ∧ closure P.innerPatch.domain ⊆ P.domain := by
  exact P.shrink_domain_closure_compact (P.baseRadius/4) (P.fiberRadius/2)
    (div_pos P.base_pos (by norm_num)) (half_pos P.fiber_pos) (by linarith [P.base_pos])
    (half_lt_self P.fiber_pos)

theorem continuousOn_zeroSection_closedBall (P : RegularProductChart C)
    (r : ℝ) (hr : r < P.baseRadius) :
    ContinuousOn P.zeroSection (closedBall P.baseCenter r) := by
  intro z hz
  have hzero : ContinuousAt (fun w : ℂ => P.chart.symm (w, (0 : ℂ))) z :=
    (P.continuousAt_inverse_zero (closedBall_subset_ball hr hz)).comp₂
      (g := fun w : ℂ => w) (h := fun _ : ℂ => (0 : ℂ))
      continuousAt_id continuousAt_const
  exact hzero.continuousWithinAt

theorem intermediate_center_compact_closure [T2Space X] (P : RegularProductChart C) :
    IsCompact (closure P.intermediatePatch.center) ∧
      closure P.intermediatePatch.center ⊆ P.center := by
  have hcl := Ueda.Cover.closure_image_ball_subset_and_compact P.zeroSection P.baseCenter
    (P.baseRadius/2) (3*P.baseRadius/4) (by linarith [P.base_pos])
    (P.continuousOn_zeroSection_closedBall _ (by linarith [P.base_pos]))
  rw [P.intermediate_center_eq]
  refine ⟨hcl.2, hcl.1.trans ?_⟩
  rw [P.center_eq_image]
  exact image_mono (ball_subset_ball (by linarith [P.base_pos]))

end RegularProductChart

/-- Compactness selects the inner cover, not only the larger neighborhoods.
The outer product charts are supplied locally; a finite list is an OUTPUT. -/
theorem exists_finite_inner_regular_cover
    (C K : Set X) (hK : IsCompact K) (hKC : K ⊆ C)
    (hlocal : ∀ x ∈ K, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ t : Finset (RegularProductChart C), K ⊆ ⋃ P ∈ t, P.innerPatch.center := by
  classical
  have hcover : K ⊆ ⋃ P : RegularProductChart C, P.innerPatch.domain := by
    intro x hx
    obtain ⟨P, hp⟩ := hlocal x hx
    obtain ⟨Q, _, _, hq⟩ := P.exists_inner_patch_containing hp
    exact mem_iUnion.mpr ⟨Q, hq.2⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun P : RegularProductChart C => P.innerPatch.domain)
    (fun P => P.innerPatch.domain_open) hcover
  refine ⟨t, ?_⟩
  intro x hx
  obtain ⟨P, hp⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hPt, hxP⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hPt, hKC hx, hxP⟩⟩

/-- Cover the actual compact remainder while preserving every singular patch.
The local regular-coordinate premise is visible; analytic singular-locus and
frame theorems have not silently been imported as new background axioms. -/
theorem exists_finite_regular_cover_completing_singular
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    {J : Type*} [Fintype J] {p : J → X} {s : J → X → ℂ} {O : J → Set X}
    (F : FiniteSingularPatchFamily p s O) (C : Set X) (hC : IsCompact C)
    (hcenter : ∀ j, (F.patch j).center = C ∩ (F.patch j).domain)
    (hlocal : ∀ x ∈ F.outside C, ∃ P : RegularProductChart C, x ∈ P.center) :
    ∃ t : Finset (RegularProductChart C),
      F.outside C ⊆ ⋃ P ∈ t, P.innerPatch.center ∧
      C ⊆ (⋃ j, (F.patch j).center) ∪ (⋃ P ∈ t, P.innerPatch.center) := by
  obtain ⟨t, ht⟩ := exists_finite_inner_regular_cover C (F.outside C)
    (F.outside_compact hC) (fun _ hx => hx.1) hlocal
  refine ⟨t, ht, ?_⟩
  intro x hx
  rcases F.covered_by_inner_and_outside C hx with hsing | hreg
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hsing
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [hcenter j]
    exact ⟨hx, (F.patch j).innerDomain_subset hj⟩
  · exact Or.inr (ht hreg)

end
end Ueda.Extension
