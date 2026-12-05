module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic.Ring

/-!
# Cancellation modulo the square of a principal ideal

Status: UNCOMPILED proof scripts; no claim of kernel acceptance.

These algebraic lemmas isolate the precise first-order comparison needed
for scalar defining functions. The cancellation assumption is explicit
here and is DERIVED from the thin-centre condition for actual holomorphic
point germs in `GeneratorComparison`. No integral-domain assumption on a
singular centre, and no flatness or parallelism postulate, is used.
-/

open Set
namespace Ueda.Main

variable {R : Type*} [CommRing R]

/-- For a regular generator s of I, multiplication by s identifies the
coefficient condition a in I with a*s in I^2. -/
public theorem mul_generator_mem_square_iff
    (I : Ideal R) (s : R) (hgen : Ideal.span ({s} : Set R) = I)
    (hcancel : Function.Injective (fun a : R => a * s)) (a : R) :
    a * s ∈ I ^ 2 ↔ a ∈ I := by
  rw [← hgen, Ideal.span_singleton_pow]
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    have hab : a = s * b := hcancel (by
      calc
        a * s = s ^ 2 * b := hb
        _ = (s * b) * s := by ring)
    exact Ideal.mem_span_singleton.mpr ⟨b, hab⟩
  · intro ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    exact Ideal.mem_span_singleton.mpr ⟨b, by rw [hb]; ring⟩

/-- A comparison u=a*s is first-order normalized exactly when a is one
in the centre's local quotient ring. This is NOT equivalent merely to
having a(p)=1 at a single point. -/
public theorem unit_multiple_firstOrder_iff_quotient_eq_one
    (I : Ideal R) (s a : R) (hgen : Ideal.span ({s} : Set R) = I)
    (hcancel : Function.Injective (fun b : R => b * s)) :
    a * s - s ∈ I ^ 2 ↔ Ideal.Quotient.mk I a = 1 := by
  have hfactor : a * s - s = (a - 1) * s := by ring
  rw [hfactor, mul_generator_mem_square_iff I s hgen hcancel]
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem a).symm

/-- Compare an exact transition between u=a*s and v=b*t with the
first-order transition s=sigma*t modulo I^2. The comparison coefficients
then satisfy the expected Hom transition relation modulo I. -/
public theorem conormal_comparison_relation
    (I : Ideal R) (s t a b sigma tau : R)
    (ht : Ideal.span ({t} : Set R) = I)
    (hcancel : Function.Injective (fun c : R => c * t))
    (hfirst : s - sigma * t ∈ I ^ 2)
    (hexact : a * s = tau * (b * t)) :
    Ideal.Quotient.mk I (a * sigma) = Ideal.Quotient.mk I (tau * b) := by
  apply Ideal.Quotient.eq.mpr
  apply (mul_generator_mem_square_iff I t ht hcancel (a * sigma - tau * b)).mp
  have hm : a * (s - sigma * t) ∈ I ^ 2 :=
    Ideal.mul_mem_left (I ^ 2) a hfirst
  have hid : (a * sigma - tau * b) * t = -(a * (s - sigma * t)) := by
    calc
      (a * sigma - tau * b) * t = a * sigma * t - tau * (b * t) := by ring
      _ = a * sigma * t - a * s := by rw [← hexact]
      _ = -(a * (s - sigma * t)) := by ring
  rw [hid]
  exact (I ^ 2).neg_mem hm

end Ueda.Main
