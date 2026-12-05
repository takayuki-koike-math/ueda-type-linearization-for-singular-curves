module

public import UedaTypeLinearization.CoverConstruction.CechPullbackEstimate
public import UedaTypeLinearization.Main.SmallDivisors

/-! Explicit constants after metric transfer, and the precise n+1 shift.
The arithmetic is proved. Construction of the geometric distance and
the specialized smooth uniform estimate remain separate obligations. -/

@[expose] public section
open Set
open scoped BigOperators Topology Manifold ContDiff
namespace Ueda.Main
noncomputable section

def transferConstant (KY c R : ℝ) : ℝ := KY / c + R

theorem transferConstant_pos (KY c R : ℝ) (hKY : 0 < KY) (hc : 0 < c)
    (hR : 0 ≤ R) : 0 < transferConstant KY c R :=
  add_pos_of_pos_of_nonneg (div_pos hKY hc) hR

variable {H : Type*} [CommGroup H] [MetricSpace H]

def geometricK (g : H) (KT : ℝ) (n : ℕ) : ℝ := KT / powerDistance g (n + 1)

theorem geometricK_pos (g : H) (KT c alpha : ℝ) (hKT : 0 < KT) (hc : 0 < c)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (n : ℕ) : 0 < geometricK g KT n :=
  div_pos hKT (powerDistance_pos_of_diophantine g c alpha hc hlower (n + 1) (by omega))

theorem geometricK_polynomial (g : H) (KT c alpha : ℝ) (hKT : 0 < KT) (hc : 0 < c)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (n : ℕ) : geometricK g KT n ≤ (KT / c) * ((n + 1 : ℕ) : ℝ) ^ alpha := by
  simpa only [geometricK, inv_div] using
    scaled_distance_reciprocal g c alpha KT hc hKT hlower (n + 1) (by omega)

/-- The extension constant is the same D in every degree. K is now an
explicit sequence, so no hKbound or hcost is assumed by this constructor. -/
def geometricSmallDivisorControl
    (g : H) (hinvariant : ∀ a b c : H, dist (a * c) (b * c) = dist a b)
    (KT D c alpha : ℝ) (hKT : 0 < KT) (hD : 0 < D) (hc : 0 < c) (halpha : 0 < alpha)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n) :
    SmallDivisorControl (geometricK g KT) (fun _ => D) :=
  SmallDivisorControl.ofDiophantine (geometricK g KT) (fun _ => D)
    (fun n => (geometricK_pos g KT c alpha hKT hc hlower n).le) (fun _ => hD.le)
    g hinvariant c alpha KT D hc halpha hKT hD hlower (fun _ => le_rfl) (fun _ => le_rfl)

theorem geometric_cost_exact (g : H) (KT D : ℝ) (n : ℕ) :
    2 * geometricK g KT n * D = (powerDistance g (n + 1) / (2 * D * KT))⁻¹ := by
  rw [geometricK, inv_div]
  ring

/-- This specialization applies only after a root-of-unity gauge has been
constructed; torsion of the bundle alone is not this pointwise premise. -/
theorem inverse_power_mod (t : ℂ) (m n : ℕ) (ht : t ^ m = 1) :
    t⁻¹ ^ n = t⁻¹ ^ (n % m) := by
  have hi : t⁻¹ ^ m = 1 := by rw [inv_pow, ht, inv_one]
  calc
    t⁻¹ ^ n = t⁻¹ ^ (n % m + m * (n / m)) := by rw [Nat.mod_add_div]
    _ = t⁻¹ ^ (n % m) := by rw [pow_add, pow_mul, hi, one_pow, mul_one]

def torsionIndex (m : ℕ) (hm : 0 < m) (n : ℕ) : Fin m :=
  ⟨(n + 1) % m, Nat.mod_lt _ hm⟩

def torsionK (m : ℕ) (hm : 0 < m) (k : Fin m → ℝ) (n : ℕ) : ℝ :=
  k (torsionIndex m hm n)

def torsionCostBound (m : ℕ) (k : Fin m → ℝ) (D : ℝ) : ℝ :=
  1 + ∑ r : Fin m, |2 * k r * D|

theorem torsionCostBound_pos (m : ℕ) (k : Fin m → ℝ) (D : ℝ) :
    0 < torsionCostBound m k D := by
  have hs : 0 ≤ ∑ r : Fin m, |2 * k r * D| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  unfold torsionCostBound
  linarith

theorem torsion_cost_le (m : ℕ) (hm : 0 < m) (k : Fin m → ℝ) (D : ℝ) (n : ℕ) :
    2 * torsionK m hm k n * D ≤ torsionCostBound m k D := by
  have hs : |2 * k (torsionIndex m hm n) * D| ≤ ∑ r : Fin m, |2 * k r * D| :=
    Finset.single_le_sum (fun r _ => abs_nonneg (2 * k r * D))
      (Finset.mem_univ (Main.torsionIndex m hm n))
  have habs := le_abs_self (2 * k (torsionIndex m hm n) * D)
  unfold torsionK torsionCostBound
  linarith

def torsionSmallDivisorControl (m : ℕ) (hm : 0 < m) (k : Fin m → ℝ) (D : ℝ) :
    SmallDivisorControl (torsionK m hm k) (fun _ => D) :=
  SmallDivisorControl.ofBounded _ _ (torsionCostBound m k D)
    (torsionCostBound_pos m k D) (torsion_cost_le m hm k D)

end
end Ueda.Main

namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem FunctionCechEstimate.congr_transition {C : Set X} {V : J → Set X}
    {τ σ : J → J → X → ℂ} {K : ℝ}
    (h : FunctionCechEstimate (E := E) C V σ K)
    (he : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → τ j k x = σ j k x) :
    FunctionCechEstimate (E := E) C V τ K := by
  have hprim : ∀ g a, FunctionCechPrimitive (E := E) C V τ g a ↔
      FunctionCechPrimitive (E := E) C V σ g a := by
    intro g a
    constructor <;> intro ha <;> refine ⟨ha.1, ?_⟩ <;> intro j k x hxj hxk
    · rw [← he j k x hxj hxk]; exact ha.2 j k x hxj hxk
    · rw [he j k x hxj hxk]; exact ha.2 j k x hxj hxk
  intro g B hB hg ha
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb, hn⟩ := h g B hB hg ⟨a, (hprim g a).mp ha⟩
  exact ⟨b, (hprim g b).mpr hb, hn⟩

/-- A unitary constant change of frame preserves the SAME estimate constant.
The transition functions may still vary locally on disconnected overlaps. -/
theorem FunctionCechEstimate.unitary_gauge {C : Set X} {V : J → Set X}
    {τ σ : J → J → X → ℂ} {K : ℝ}
    (h : FunctionCechEstimate (E := E) C V σ K)
    (u : J → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (hframe : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k →
      σ j k x * u k = u j * τ j k x) :
    FunctionCechEstimate (E := E) C V τ K := by
  have hne : ∀ j, u j ≠ 0 := by
    intro j hz
    have hn := hu j
    rw [hz, norm_zero] at hn
    norm_num at hn
  intro g B hB hg ha
  obtain ⟨a, ha⟩ := ha
  let g' : J → J → X → ℂ := fun j k x => u j * g j k x
  have hprim : FunctionCechPrimitive (E := E) C V σ g' (fun j x => u j * a j x) := by
    refine ⟨fun j => (ha.1 j).const_mul _ (u j), ?_⟩
    intro j k x hxj hxk
    change σ j k x * (u k * a k x) - u j * a j x = u j * g j k x
    rw [← mul_assoc, hframe j k x hxj hxk, mul_assoc, ← mul_sub, ha.2 j k x hxj hxk]
  have hgn : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖g' j k x‖ ≤ B := by
    intro j k x hxj hxk
    change ‖u j * g j k x‖ ≤ B
    rw [norm_mul, hu, one_mul]
    exact hg j k x hxj hxk
  obtain ⟨b, hb, hn⟩ := h g' B hB hgn ⟨_, hprim⟩
  refine ⟨fun j x => (u j)⁻¹ * b j x, ⟨fun j => (hb.1 j).const_mul _ _, ?_⟩, ?_⟩
  · intro j k x hxj hxk
    have ht : τ j k x * (u k)⁻¹ = (u j)⁻¹ * σ j k x := by
      calc
        τ j k x * (u k)⁻¹ = ((u j)⁻¹ * (u j * τ j k x)) * (u k)⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ (hne j), one_mul]
        _ = ((u j)⁻¹ * (σ j k x * u k)) * (u k)⁻¹ := by rw [hframe j k x hxj hxk]
        _ = (u j)⁻¹ * σ j k x := by
          rw [← mul_assoc (u j)⁻¹, mul_assoc, mul_inv_cancel₀ (hne k), mul_one]
    rw [← mul_assoc, ht, mul_assoc, ← mul_sub, hb.2 j k x hxj hxk]
    change (u j)⁻¹ * (u j * g j k x) = g j k x
    rw [← mul_assoc, inv_mul_cancel₀ (hne j), one_mul]
  · intro j x hx
    rw [norm_mul, norm_inv, hu j, inv_one, one_mul]
    exact hn j x hx

/-- Torsion in the original frames only requires t^m to be a coboundary.
It does NOT require t^m=1 pointwise in those prescribed frames. -/
theorem torsion_function_estimate_of_trivialization (C : Set X) (V : J → Set X)
    (t : J → J → X → ℂ) (m : ℕ) (hm : 0 < m)
    (u : J → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (htriv : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → t j k x ^ m = u j / u k)
    (k : Fin m → ℝ)
    (hfinite : ∀ r : Fin m, FunctionCechEstimate (E := E) C V
      (fun j k x => (t j k x)⁻¹ ^ r.val) (k r)) (n : ℕ) :
    FunctionCechEstimate (E := E) C V (fun j k x => (t j k x)⁻¹ ^ (n + 1))
      (Main.torsionK m hm k n) := by
  apply (hfinite (Main.torsionIndex m hm n)).unitary_gauge
    (fun j => u j ^ ((n + 1) / m)) (by intro j; rw [norm_pow, hu j, one_pow])
  intro j k x hxj hxk
  have hne : u j ≠ 0 := by
    intro hz
    have hn := hu j
    rw [hz, norm_zero] at hn
    norm_num at hn
  change (t j k x)⁻¹ ^ ((n + 1) % m) * u k ^ ((n + 1) / m) =
    u j ^ ((n + 1) / m) * (t j k x)⁻¹ ^ (n + 1)
  conv_rhs => arg 2; rw [← Nat.mod_add_div (n + 1) m]
  rw [pow_add, pow_mul, inv_pow (t j k x) m, htriv j k x hxj hxk, inv_div, div_pow]
  field_simp [hne]

/-- Finite analytic estimates include residue zero. This avoids the invalid
division by the zero distance of a trivial power in the torsion case. -/
theorem torsion_function_estimate (C : Set X) (V : J → Set X)
    (t : J → J → X → ℂ) (m : ℕ) (hm : 0 < m)
    (ht : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → t j k x ^ m = 1)
    (k : Fin m → ℝ)
    (hfinite : ∀ r : Fin m, FunctionCechEstimate (E := E) C V
      (fun j k x => (t j k x)⁻¹ ^ r.val) (k r)) (n : ℕ) :
    FunctionCechEstimate (E := E) C V (fun j k x => (t j k x)⁻¹ ^ (n + 1))
      (Main.torsionK m hm k n) := by
  apply (hfinite (Main.torsionIndex m hm n)).congr_transition
  intro j k x hxj hxk
  exact Main.inverse_power_mod (t j k x) m (n + 1) (ht j k x hxj hxk)

end
end Ueda
