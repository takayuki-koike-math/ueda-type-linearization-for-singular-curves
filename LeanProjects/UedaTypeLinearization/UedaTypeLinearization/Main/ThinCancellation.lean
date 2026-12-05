module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic

/-!
# Cancellation across a centre with empty interior

Status: UNCOMPILED proof scripts.

No division by a defining function at its zeroes occurs. Equality is first
proved off the centre and then extended by continuity. This is the step
needed for roots-of-unity identities and cocycles on the FULL overlaps.
-/

open scoped Topology
open Set Filter

namespace Ueda.Main

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Every nonempty open set meets the complement of a set with empty
interior. No assumption that the centre is closed is needed here. -/
public theorem exists_mem_open_not_mem_of_empty_interior
    (Z U : Set X) (hZ : interior Z = ∅) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, x ∉ Z := by
  by_contra h
  have hUZ : U ⊆ Z := by
    intro x hx
    by_contra hxZ
    exact h ⟨x, hx, hxZ⟩
  obtain ⟨x, hx⟩ := hne
  have hxi : x ∈ interior Z := interior_maximal hUZ hU hx
  simpa only [hZ, mem_empty_iff_false] using hxi

/-- Continuous functions equal off a thin centre are equal on the entire
open domain, including singular and intersection points of the centre. -/
public theorem continuousOn_eq_of_eq_off_empty_interior
    (Z U : Set X) (hZ : interior Z = ∅) (hU : IsOpen U)
    (a b : X → ℂ) (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (heq : ∀ x ∈ U, x ∉ Z → a x = b x) : EqOn a b U := by
  intro p hp
  by_contra hpne
  have hd : ContinuousAt (fun x => a x - b x) p :=
    (ha.continuousAt (hU.mem_nhds hp)).sub (hb.continuousAt (hU.mem_nhds hp))
  have hne : ∀ᶠ x in 𝓝 p, a x - b x ≠ 0 :=
    hd.eventually_ne (sub_ne_zero.mpr hpne)
  have hN : ∀ᶠ x in 𝓝 p, x ∈ U ∧ a x - b x ≠ 0 :=
    Filter.Eventually.and (hU.mem_nhds hp) hne
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hN
  obtain ⟨x, hx, hxZ⟩ := exists_mem_open_not_mem_of_empty_interior Z W hZ hW ⟨p, hpW⟩
  exact (hWsub hx).2 (sub_eq_zero.mpr (heq x (hWsub hx).1 hxZ))

/-- Cancellation is valid on a full open domain if the cancelled scalar
is nonzero away from an empty-interior set. -/
public theorem continuousOn_mul_cancel_off_empty_interior
    (Z U : Set X) (hZ : interior Z = ∅) (hU : IsOpen U)
    (a b s : X → ℂ) (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hs : ∀ x ∈ U, x ∉ Z → s x ≠ 0)
    (heq : ∀ x ∈ U, a x * s x = b x * s x) : EqOn a b U := by
  apply continuousOn_eq_of_eq_off_empty_interior Z U hZ hU a b ha hb
  intro x hx hxZ
  exact mul_right_cancel₀ (hs x hx hxZ) (heq x hx)

/-- A locally defined transition between equal m-th powers has m-th
power one even at the common zeroes. -/
public theorem transition_pow_eq_one_of_equal_powers
    (Z U : Set X) (hZ : interior Z = ∅) (hU : IsOpen U)
    (a u v : X → ℂ) (ha : ContinuousOn a U) (m : ℕ)
    (hv : ∀ x ∈ U, x ∉ Z → v x ≠ 0)
    (huv : ∀ x ∈ U, u x = a x * v x)
    (hpow : ∀ x ∈ U, u x ^ m = v x ^ m) :
    ∀ x ∈ U, a x ^ m = 1 := by
  apply continuousOn_mul_cancel_off_empty_interior Z U hZ hU
    (fun x => a x ^ m) (fun _ => 1) (fun x => v x ^ m)
    (ha.pow m) continuousOn_const
    (fun x hx hxZ => pow_ne_zero m (hv x hx hxZ))
  intro x hx
  calc
    a x ^ m * v x ^ m = (a x * v x) ^ m := (mul_pow _ _ _).symm
    _ = u x ^ m := by rw [← huv x hx]
    _ = v x ^ m := hpow x hx
    _ = 1 * v x ^ m := (one_mul _).symm

/-- Constants representing the same ratio on a nonempty open set are
unique, even when the specified base point lies on the centre. -/
public theorem constant_ratio_unique_on_open
    (Z U : Set X) (hZ : interior Z = ∅) (hU : IsOpen U) (hne : U.Nonempty)
    (s : X → ℂ) (hs : ∀ x ∈ U, x ∉ Z → s x ≠ 0) (a b : ℂ)
    (heq : ∀ x ∈ U, a * s x = b * s x) : a = b := by
  obtain ⟨x, hx, hxZ⟩ := exists_mem_open_not_mem_of_empty_interior Z U hZ hU hne
  exact mul_right_cancel₀ (hs x hx hxZ) (heq x hx)

end

end Ueda.Main
