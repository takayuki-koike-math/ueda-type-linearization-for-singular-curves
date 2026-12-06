module
public import UedaTypeLinearization.Background.AnalyticFunctionRealization
public import Mathlib.Topology.Order.Compact

/-! Stein domains in C², expressed by holomorphic convexity and
holomorphic separation. Countability and global holomorphic coordinates
are automatic for open subsets of C². Polydiscs are proved to satisfy
these conditions; no Steinness assumption is added to C01. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

def HolomorphicHull (D : Opens (ℂ × ℂ)) (K : Set D) : Set D :=
  {p | ∀ (f : ℂ × ℂ → ℂ), ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f D →
    ∀ r : ℝ, (∀ q ∈ K, ‖f q‖ ≤ r) → ‖f p‖ ≤ r}

def HolomorphicallyConvex (D : Opens (ℂ × ℂ)) : Prop :=
  ∀ K : Set D, IsCompact K → IsCompact (HolomorphicHull D K)

def HolomorphicallySeparatesPoints (D : Opens (ℂ × ℂ)) : Prop :=
  ∀ p q : D, p ≠ q → ∃ f : ℂ × ℂ → ℂ,
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f D ∧ f p ≠ f q

def IsStein (D : Opens (ℂ × ℂ)) : Prop :=
  HolomorphicallyConvex D ∧ HolomorphicallySeparatesPoints D

theorem plane_separates_points (D : Opens (ℂ × ℂ)) : HolomorphicallySeparatesPoints D := by
  intro p q hpq
  have he : (p : ℂ × ℂ) ≠ q := fun h => hpq (Subtype.ext h)
  by_cases h : (p : ℂ × ℂ).1 = (q : ℂ × ℂ).1
  · refine ⟨Prod.snd, contDiff_snd.contMDiff.contMDiffOn, ?_⟩
    intro h'; exact he (Prod.ext h h')
  · exact ⟨Prod.fst, contDiff_fst.contMDiff.contMDiffOn, h⟩

theorem holomorphicHull_isClosed (D : Opens (ℂ × ℂ)) (K : Set D) :
    IsClosed (HolomorphicHull D K) := by
  have he : HolomorphicHull D K =
      ⋂ (f : ℂ × ℂ → ℂ), ⋂ (_ : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f D),
        ⋂ r : ℝ, ⋂ (_ : ∀ q ∈ K, ‖f q‖ ≤ r), {p : D | ‖f p‖ ≤ r} := by
    ext p
    simp only [HolomorphicHull, mem_setOf_eq, mem_iInter]
  rw [he]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro hf
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro _
  exact isClosed_le (continuousOn_iff_continuous_restrict.mp hf.continuousOn).norm continuous_const

def polydisc (a b : ℝ) : Opens (ℂ × ℂ) :=
  ⟨Extension.planePolydisc a b, Metric.isOpen_ball.prod Metric.isOpen_ball⟩

theorem polydisc_isStein (a b : ℝ) : IsStein (polydisc a b) := by
  refine ⟨?_, plane_separates_points _⟩
  intro K hK
  let D := polydisc a b
  by_cases hn : K.Nonempty
  · have hc1 : Continuous (fun p : D => ‖(p : ℂ × ℂ).1‖) := continuous_subtype_val.fst.norm
    have hc2 : Continuous (fun p : D => ‖(p : ℂ × ℂ).2‖) := continuous_subtype_val.snd.norm
    obtain ⟨p, hp, hmax1⟩ := hK.exists_isMaxOn hn hc1.continuousOn
    obtain ⟨q, hq, hmax2⟩ := hK.exists_isMaxOn hn hc2.continuousOn
    let r := ‖(p : ℂ × ℂ).1‖
    let s := ‖(q : ℂ × ℂ).2‖
    have hra : r < a := by simpa only [Metric.mem_ball, dist_zero_right] using p.property.1
    have hsb : s < b := by simpa only [Metric.mem_ball, dist_zero_right] using q.property.2
    let P := Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ) s
    have hP : IsCompact P := (isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) s)
    have hPD : P ⊆ D := by
      intro z hz
      exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using
        (show ‖z.1‖ ≤ r from by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1).trans_lt hra,
        by simpa only [Metric.mem_ball, dist_zero_right] using
        (show ‖z.2‖ ≤ s from by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2).trans_lt hsb⟩
    letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
    let j : P → D := fun z => ⟨z, hPD z.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    apply (isCompact_range hj).of_isClosed_subset (holomorphicHull_isClosed D K)
    intro z hz
    have hz1 : ‖(z : ℂ × ℂ).1‖ ≤ r :=
      hz Prod.fst contDiff_fst.contMDiff.contMDiffOn r (fun x hx => hmax1 hx)
    have hz2 : ‖(z : ℂ × ℂ).2‖ ≤ s :=
      hz Prod.snd contDiff_snd.contMDiff.contMDiffOn s (fun x hx => hmax2 hx)
    exact ⟨⟨z, ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hz1,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hz2⟩⟩, rfl⟩
  · have hempty : HolomorphicHull D K = ∅ := by
      apply Set.Subset.antisymm ?_ (empty_subset _)
      intro p hp
      have h := hp (fun _ => 0) contMDiffOn_const (-1) (fun q hq => (hn ⟨q, hq⟩).elim)
      norm_num at h
    rw [hempty]
    exact isCompact_empty

end
end Ueda.AnalyticSheaf
