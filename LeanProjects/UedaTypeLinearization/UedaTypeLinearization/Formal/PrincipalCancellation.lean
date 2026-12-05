module

public import UedaTypeLinearization.FormalGeometricAssembly

/-! The exact one-order loss in cancellation by a regular principal
generator. These are algebraic proofs, including cancellation in actual
finite quotient rings and the reduced first-order comparison. -/

@[expose] public section
open Set
namespace Ueda.Formal
variable {R : Type*} [CommRing R]

theorem mul_generator_mem_power_succ_iff (I : Ideal R) (s : R)
    (hgen : Ideal.span ({s} : Set R) = I)
    (hc : Function.Injective (fun a : R => a * s)) (a : R) (n : ℕ) :
    a * s ∈ I ^ (n + 1) ↔ a ∈ I ^ n := by
  rw [← hgen, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
    have he : a = s ^ n * b := hc (by
      calc
        a * s = s ^ (n + 1) * b := hb
        _ = (s ^ n * b) * s := by rw [pow_succ]; ring)
    exact Ideal.mem_span_singleton.mpr ⟨b, he⟩
  · intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
    exact Ideal.mem_span_singleton.mpr ⟨b, by rw [hb, pow_succ]; ring⟩

theorem quotient_cancel_generator (I : Ideal R) (s : R)
    (hgen : Ideal.span ({s} : Set R) = I)
    (hc : Function.Injective (fun a : R => a * s)) (n : ℕ)
    (a b : R ⧸ I ^ (n + 2))
    (he : a * Ideal.Quotient.mk _ s = b * Ideal.Quotient.mk _ s) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : n + 1 ≤ n + 2)) a =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : n + 1 ≤ n + 2)) b := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul] at he
  apply Ideal.Quotient.eq.mpr
  apply (mul_generator_mem_power_succ_iff I s hgen hc (x - y) (n + 1)).mp
  simpa only [sub_mul, Nat.add_assoc] using Ideal.Quotient.eq.mp he

theorem comparison_relation_mod_square (I : Ideal R) (s t a b sigma : R)
    (hgen : Ideal.span ({t} : Set R) = I)
    (hc : Function.Injective (fun c : R => c * t))
    (hfirst : s - sigma * t ∈ I ^ 2)
    (hformal : a * s - sigma * (b * t) ∈ I ^ 2) :
    Ideal.Quotient.mk I (a * sigma) = Ideal.Quotient.mk I (sigma * b) := by
  apply Ideal.Quotient.eq.mpr
  apply (Main.mul_generator_mem_square_iff I t hgen hc (a * sigma - sigma * b)).mp
  have hh : (a * sigma - sigma * b) * t =
      (a * s - sigma * (b * t)) - a * (s - sigma * t) := by ring
  rw [hh]
  exact (I ^ 2).sub_mem hformal ((I ^ 2).mul_mem_left a hfirst)

theorem comparison_reduced_coefficients_equal (I : Ideal R) (s t a b sigma : R)
    (hgen : Ideal.span ({t} : Set R) = I)
    (hc : Function.Injective (fun c : R => c * t))
    (hsigma : IsUnit sigma) (hfirst : s - sigma * t ∈ I ^ 2)
    (hformal : a * s - sigma * (b * t) ∈ I ^ 2) :
    Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
  have he := comparison_relation_mod_square I s t a b sigma hgen hc hfirst hformal
  rw [map_mul, map_mul, mul_comm (Ideal.Quotient.mk I a)] at he
  exact (hsigma.map (Ideal.Quotient.mk I)).mul_left_cancel he

end Ueda.Formal
