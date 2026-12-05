module

public import UedaTypeLinearization.Main.PowerGluing
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic

/-!
# Local holomorphic roots of a unit

Source status: NOT COMPILED. Written against the pinned mathlib source.

This implements the local-root step in the reverse direction of
Proposition 3.11. A root is constructed by normalizing h at the base point
and using a logarithm on the right half-plane. A global logarithm of h is
not assumed. In particular h(p) itself may lie on the logarithmic cut.

The last theorem STARTS from an explicit local unit factorization
f = h * s^m. It does not derive that factorization from a divisor API,
glue the roots across a cover, or compare the resulting flat structure
with the prescribed conormal frames.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- A holomorphic function nonzero at p has an m-th root on a smaller
open neighbourhood when m is positive. The chosen total representative
is nowhere zero, but holomorphicity and the power equation are asserted
only on the displayed neighbourhood. -/
public theorem exists_local_holomorphic_unit_root
    (h : X → ℂ) (Ω : Set X) (hΩ : IsOpen Ω)
    (hh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ h Ω)
    (p : X) (hp : p ∈ Ω) (hp0 : h p ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ (W : Set X) (a : X → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      (∀ x, a x ≠ 0) ∧ (∀ x ∈ W, a x ^ m = h x) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let b : X → ℂ := fun x => h x / h p
  have hb : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ b Ω := by
    simpa only [b, div_eq_mul_inv, Pi.mul_def] using
      hh.mul (contMDiffOn_const (c := (h p)⁻¹))
  let H : Set ℂ := {z | 0 < z.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  let W : Set X := Ω ∩ b ⁻¹' H
  have hW : IsOpen W := hb.continuousOn.isOpen_inter_preimage hΩ hH
  have hpW : p ∈ W := by
    refine ⟨hp, ?_⟩
    change (0 : ℝ) < (h p / h p).re
    simp [hp0]
  have hWΩ : W ⊆ Ω := inter_subset_left
  have hslit : ∀ x ∈ W, b x ∈ Complex.slitPlane := by
    intro x hx
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl hx.2
  let a : X → ℂ := fun x =>
    Complex.exp ((Complex.log (h p) + Complex.log (b x)) / (m : ℂ))
  have ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W := by
    intro x hx
    have hlog : ContMDiffWithinAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun x => Complex.log (b x)) W x :=
      (Complex.contDiffAt_log (hslit x hx)).comp_contMDiffWithinAt
        ((hb.mono hWΩ) x hx)
    simpa only [a, Function.comp_def, div_eq_mul_inv, Pi.mul_def, Pi.add_def] using
      (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).comp_contMDiffWithinAt
        (((contMDiffWithinAt_const (c := Complex.log (h p))).add hlog).mul
          (contMDiffWithinAt_const (c := (m : ℂ)⁻¹)))
  have hane : ∀ x, a x ≠ 0 := fun x => Complex.exp_ne_zero _
  refine ⟨W, a, hW, hpW, hWΩ, ha, hane, ?_⟩
  intro x hx
  have hb0 : b x ≠ 0 := Complex.slitPlane_ne_zero (hslit x hx)
  change Complex.exp ((Complex.log (h p) + Complex.log (b x)) / (m : ℂ)) ^ m = h x
  rw [← Complex.exp_natCast_mul]
  have hcancel : (m : ℂ) *
      ((Complex.log (h p) + Complex.log (b x)) / (m : ℂ)) =
        Complex.log (h p) + Complex.log (b x) := by
    field_simp [hmC] <;> ring
  rw [hcancel, Complex.exp_add, Complex.exp_log hp0, Complex.exp_log hb0]
  dsimp [b]
  field_simp [hp0] <;> ring

/-- The local construction used in the converse: a given unit
factorization f = h * s^m yields a new holomorphic defining function
u = a*s with u^m = f. Nonvanishing of a proves the zero-set assertion;
no assertion about prescribed first-order frames is inserted here. -/
public theorem exists_local_defining_root_of_unitFactorization
    (f h s : X → ℂ) (Ω : Set X) (hΩ : IsOpen Ω)
    (hh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ h Ω)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s Ω)
    (p : X) (hp : p ∈ Ω) (hp0 : h p ≠ 0) (m : ℕ) (hm : 0 < m)
    (hfactor : ∀ x ∈ Ω, f x = h x * s x ^ m) :
    ∃ (W : Set X) (a u : X → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u W ∧
      (∀ x, a x ≠ 0) ∧
      (∀ x, u x = a x * s x) ∧
      (∀ x ∈ W, u x ^ m = f x) ∧
      (∀ x, u x = 0 ↔ s x = 0) := by
  obtain ⟨W, a, hW, hpW, hWΩ, ha, hane, hapow⟩ :=
    exists_local_holomorphic_unit_root h Ω hΩ hh p hp hp0 m hm
  let u : X → ℂ := fun x => a x * s x
  refine ⟨W, a, u, hW, hpW, hWΩ, ha, ha.mul (hs.mono hWΩ), hane,
    (fun _ => rfl), ?_, ?_⟩
  · intro x hx
    change (a x * s x) ^ m = f x
    rw [mul_pow, hapow x hx, hfactor x (hWΩ hx)]
  · intro x
    simp only [u, mul_eq_zero, hane x, false_or]

end

end Ueda.Main
