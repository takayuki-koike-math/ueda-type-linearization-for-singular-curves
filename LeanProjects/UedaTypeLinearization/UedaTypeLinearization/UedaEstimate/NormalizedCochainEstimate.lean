module
public import UedaTypeLinearization.UedaEstimate.QuarterDiscCover
public import UedaTypeLinearization.UedaEstimate.FiniteCoverPropagation
public import UedaTypeLinearization.UedaEstimate.GaugeMetricControl

@[expose] public section
open Set Metric
open scoped Manifold ContDiff
namespace Ueda.UedaEstimate
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y J : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y] {V : J → Set Y}

theorem unitary_norm_comparison {t a b : ℂ} {B : ℝ}
    (ht : ‖t‖ = 1) (hδ : ‖t * b - a‖ ≤ B) : ‖a‖ ≤ ‖b‖ + B := by
  have h := norm_sub_norm_le a (t * b)
  rw [norm_sub_rev, norm_mul, ht, one_mul] at h
  linarith

namespace QuarterDiscCover
variable (Q : QuarterDiscCover V)

def inner (i : Q.Index) : Set Y := (quarter (Q.disc i)).domain

theorem inner_sub (i : Q.Index) : Q.inner i ⊆ V (Q.index i) :=
  (quarter_subset (Q.disc i)).trans (Q.subordinate i)

def refinement : Flat.Refinement V Q.inner where
  map := id
  continuous := continuous_id
  index := Q.index
  subordinate := fun i _ hy => Q.inner_sub i hy

theorem normalized_deficit {K : ℝ} (hK : 1 ≤ K)
    (hT : ∀ i j, DeficitTransfer Q.inner i j K)
    (a : J → Y → ℂ) (ha : ∀ j, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (a j) (V j))
    (hbound : ∀ j x, x ∈ V j → ‖a j x‖ ≤ 1)
    (happrox : ∀ e : ℝ, 0 < e → ∃ j x, x ∈ V j ∧ 1 - e < ‖a j x‖)
    (B : ℝ) (hB : 0 ≤ B)
    (hδ : ∀ j k x, x ∈ V j → x ∈ V k → ‖a j x‖ ≤ ‖a k x‖ + B) :
    ∀ i x, x ∈ Q.inner i → 1 - ‖a (Q.index i) x‖ ≤ 2 * K * B := by
  intro i x hx
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  let d (i : Q.Index) (y : Y) := 1 - ‖a (Q.index i) y‖
  have hd (i : Q.Index) (y : Y) (hy : y ∈ Q.inner i) : 0 ≤ d i y := by
    dsimp [d]
    linarith [hbound _ y (Q.inner_sub i hy)]
  have hl (i : Q.Index) (y z : Y) (hy : y ∈ Q.inner i) (hz : z ∈ Q.inner i) :
      d i z ≤ 5 * d i y :=
    disc_deficit (Q.disc i) ((ha _).mono (Q.subordinate i))
      (fun w hw => hbound _ w (Q.subordinate i hw)) hz hy
  have ho (i j : Q.Index) (y : Y) (hi : y ∈ Q.inner i) (hj : y ∈ Q.inner j) :
      d j y ≤ d i y + B := by
    have hh := hδ (Q.index i) (Q.index j) y (Q.inner_sub i hi) (Q.inner_sub j hj)
    dsimp [d]
    linarith
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨j, y, hy, hmax⟩ := happrox (e / K) (div_pos he hKpos)
  obtain ⟨l, hlcover⟩ := Q.covers y
  have hcompare := hδ j (Q.index l) y hy (Q.inner_sub l hlcover)
  have hprop := hT l i d B hB hd hl ho y x hlcover hx
  have heq : K * (e / K) = e := mul_div_cancel₀ e hKpos.ne'
  dsimp [d] at hprop
  nlinarith

/-- The five-error phase estimate on all inner overlaps, including every
component of a disconnected overlap. -/
theorem normalized_phase_gauge {K : ℝ} (hK : 1 ≤ K)
    (a : J → Y → ℂ) (ha : ∀ j, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (a j) (V j))
    (hbound : ∀ j x, x ∈ V j → ‖a j x‖ ≤ 1)
    (t : Flat.Cocycle V) (B : ℝ) (hB : 0 ≤ B) (hsmall : 2 * K * B < 1)
    (hdef : ∀ i x, x ∈ Q.inner i → 1 - ‖a (Q.index i) x‖ ≤ 2 * K * B)
    (hδ : ∀ j k x, x ∈ V j → x ∈ V k → ‖t.toComplex V j k x * a k x - a j x‖ ≤ B) :
    ∃ u : Q.Index → Circle, ∀ i j (x : ↥(Q.inner i ∩ Q.inner j)),
      ‖((Q.refinement.pull V Q.inner t).val i j x : ℂ) * (u j : ℂ) - (u i : ℂ)‖ ≤
        (1 + 20 * K) * B := by
  classical
  choose p hp using fun i : Q.Index => disc_nonempty (quarter (Q.disc i))
  have hne (i : Q.Index) : a (Q.index i) (p i) ≠ 0 := by
    intro hz
    have hh := hdef i (p i) (hp i)
    rw [hz, norm_zero] at hh
    linarith
  let u (i : Q.Index) : Circle := ⟨UedaNext.phase (a (Q.index i) (p i)),
    mem_sphere_zero_iff_norm.mpr (UedaNext.norm_phase (hne i))⟩
  refine ⟨u, ?_⟩
  intro i j x
  have hoi : ‖a (Q.index i) x - a (Q.index i) (p i)‖ ≤ (8 * K) * B := by
    have hh := disc_oscillation (Q.disc i) ((ha _).mono (Q.subordinate i))
      (fun z hz => hbound _ z (Q.subordinate i hz)) x.property.1 (hp i)
    have hdi := hdef i (p i) (hp i)
    nlinarith
  have hoj : ‖a (Q.index j) (p j) - a (Q.index j) x‖ ≤ (8 * K) * B := by
    rw [norm_sub_rev]
    have hh := disc_oscillation (Q.disc j) ((ha _).mono (Q.subordinate j))
      (fun z hz => hbound _ z (Q.subordinate j hz)) x.property.2 (hp j)
    have hdj := hdef j (p j) (hp j)
    nlinarith
  have hh := UedaNext.phase_overlap_bound (A := 8 * K) (D := 2 * K)
    (hne i) (hne j) (hbound _ _ (Q.inner_sub i (hp i)))
    (hbound _ _ (Q.inner_sub j (hp j))) (t.toComplex_unit V _ _ x)
    (hdef i _ (hp i)) (hdef j _ (hp j)) hoi hoj
    (hδ _ _ x (Q.inner_sub i x.property.1) (Q.inner_sub j x.property.2))
  rw [show (1 + 2 * (8 * K) + 2 * (2 * K)) = 1 + 20 * K by ring] at hh
  rw [t.toComplex_on V _ _ x (Q.inner_sub i x.property.1) (Q.inner_sub j x.property.2)] at hh
  exact hh

end QuarterDiscCover
end
end Ueda.UedaEstimate
