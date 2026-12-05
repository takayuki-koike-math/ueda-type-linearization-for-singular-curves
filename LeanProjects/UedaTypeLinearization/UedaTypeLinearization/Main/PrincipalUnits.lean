module

public import UedaTypeLinearization.Main.LocalRoots
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Span

/-!
# From equal principal point ideals to local holomorphic unit factors

Status: UNCOMPILED proof scripts. No kernel acceptance has been checked.

Unlike the round-2 local-root lemma, the main construction in this file
starts from an equality of principal ideals in the existing ACTUAL
holomorphic point ring. It extracts the unit there, chooses a holomorphic
representative, and shrinks to an open set on which the representative is
nonzero and the factorization holds pointwise.

The ring argument works in a commutative local ring; no domain or
non-zero-divisor assumption is added. An analytic Cartier-divisor API is
not being silently identified with these point-ideal equalities.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- In a local ring, any two generators of the same principal ideal differ
by a unit. The zero ideal is included. -/
public theorem exists_unit_mul_of_span_singleton_eq
    {R : Type*} [CommRing R] [IsLocalRing R] (a b : R)
    (hab : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃ e : Rˣ, a = (e : R) * b := by
  have ha : a ∈ Ideal.span ({b} : Set R) := by
    rw [← hab]
    exact Ideal.subset_span (mem_singleton a)
  have hb : b ∈ Ideal.span ({a} : Set R) := by
    rw [hab]
    exact Ideal.subset_span (mem_singleton b)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by simpa only [hb0, zero_mul] using hr
    exact ⟨1, by simp [ha0, hb0]⟩
  have hzero : (1 - r * s) * b = 0 := by
    calc
      (1 - r * s) * b = b - b * r * s := by ring
      _ = b - a * s := by rw [← hr]
      _ = 0 := sub_eq_zero.mpr hs
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (r * s) with hrs | hrs
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hrs
    have hrunit : IsUnit r := isUnit_iff_exists_inv.mpr
      ⟨s * v, by simpa only [mul_assoc] using hv⟩
    obtain ⟨e, he⟩ := hrunit
    exact ⟨e, by rw [he, hr, mul_comm]⟩
  · obtain ⟨e, he⟩ := hrs
    have hbzero : b = 0 := by
      calc
        b = (↑(e⁻¹) : R) * ((1 - r * s) * b) := by rw [← he]; simp
        _ = 0 := by rw [hzero, mul_zero]
    exact (hb0 hbzero).elim

/-- Unit multiplication preserves the principal ideal, with an explicit
witness for the reverse inclusion. -/
public theorem span_singleton_mul_unit
    {R : Type*} [CommRing R] (e : Rˣ) (b : R) :
    Ideal.span ({(e : R) * b} : Set R) = Ideal.span ({b} : Set R) := by
  exact Ideal.span_singleton_mul_left_unit e.isUnit b

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- The point germ is unchanged by restricting its open representative. -/
public theorem scalarPointGerm_restrict
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (p : X) (hp : p ∈ W) :
    scalarPointGerm W hW f (hf.mono hWV) p hp =
      scalarPointGerm V hV f hf p (hWV hp) := by
  apply Subtype.ext
  rfl

/-- Different functions with equal local representatives give equal
holomorphic germs, even when their open domains differ. -/
public theorem scalarPointGerm_eq_of_eventuallyEq
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (f g : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g W)
    (p : X) (hpV : p ∈ V) (hpW : p ∈ W)
    (heq : f =ᶠ[𝓝 p] g) :
    scalarPointGerm V hV f hf p hpV = scalarPointGerm W hW g hg p hpW := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  simpa only [nhdsSet_singleton] using heq

public theorem scalarPointGerm_mul
    (V : Set X) (hV : IsOpen V) (f g : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V) (p : X) (hp : p ∈ V) :
    scalarPointGerm V hV (fun x => f x * g x) (hf.mul hg) p hp =
      scalarPointGerm V hV f hf p hp * scalarPointGerm V hV g hg p hp := by
  apply Subtype.ext
  rfl

public theorem scalarPointGerm_pow
    (V : Set X) (hV : IsOpen V) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V) (p : X) (hp : p ∈ V) (m : ℕ) :
    scalarPointGerm V hV (fun x => f x ^ m) (hf.pow m) p hp =
      scalarPointGerm V hV f hf p hp ^ m := by
  apply Subtype.ext
  exact map_pow (Germ.coeRingHom (R := ℂ) (𝓝ˢ ({p} : Set X))) f m

/-- Extract a genuine local, nowhere-zero holomorphic factor from a
principal-ideal equality. The factorization is an OUTPUT, not a field of
the input data. -/
public theorem exists_local_unit_factor_of_pointIdeal_eq
    (f g : X → ℂ) (V : Set X) (hV : IsOpen V)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V)
    (p : X) (hp : p ∈ V)
    (hideal : Ideal.span {scalarPointGerm V hV f hf p hp} =
      Ideal.span {scalarPointGerm V hV g hg p hp}) :
    ∃ (W : Set X) (a : X → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      (∀ x ∈ W, a x ≠ 0) ∧ (∀ x ∈ W, f x = a x * g x) := by
  obtain ⟨e, he⟩ := exists_unit_mul_of_span_singleton_eq
    (scalarPointGerm V hV f hf p hp) (scalarPointGerm V hV g hg p hp) hideal
  let q : HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) := e
  obtain ⟨a, ha, hahol⟩ := q.property
  have ha0 : a p ≠ 0 := by
    have hq : IsUnit (holomorphicValue 𝓘(ℂ, E) p (mem_singleton p) q) :=
      e.isUnit.map (holomorphicValue 𝓘(ℂ, E) p (mem_singleton p))
    rw [holomorphicValue_representative 𝓘(ℂ, E) q a ha p (mem_singleton p)] at hq
    exact hq.ne_zero
  have hhol : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x := by
    simpa only [nhdsSet_singleton] using hahol
  have hne : ∀ᶠ x in 𝓝 p, a x ≠ 0 :=
    hhol.self_of_nhds.continuousAt.eventually_ne ha0
  have heq : ∀ᶠ x in 𝓝 p, f x = a x * g x := by
    have hv := congrArg Subtype.val he
    change (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      q.val * (g : Germ (𝓝ˢ ({p} : Set X)) ℂ) at hv
    rw [← ha] at hv
    change (f : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
      ((fun x => a x * g x) : Germ (𝓝ˢ ({p} : Set X)) ℂ) at hv
    simpa only [nhdsSet_singleton, Filter.EventuallyEq] using (Germ.coe_eq.mp hv)
  have hN : ∀ᶠ x in 𝓝 p,
      x ∈ V ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 ∧ f x = a x * g x := by
    filter_upwards [hV.mem_nhds hp, hhol, hne, heq] with x hx hxhol hxne hxeq
    exact ⟨hx, hxhol, hxne, hxeq⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp hN
  exact ⟨W, a, hW, hpW, fun x hx => (hWsub hx).1,
    fun x hx => (hWsub hx).2.1.contMDiffWithinAt,
    fun x hx => (hWsub hx).2.2.1, fun x hx => (hWsub hx).2.2.2⟩

/-- Equal point ideals (f)_p=(s^m)_p yield a local defining root.
This eliminates the explicit f=h*s^m input used in round 2. -/
public theorem exists_local_defining_root_of_pointIdeal_pow
    (f s : X → ℂ) (V : Set X) (hV : IsOpen V)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s V)
    (p : X) (hp : p ∈ V) (m : ℕ) (hm : 0 < m)
    (hideal : Ideal.span {scalarPointGerm V hV f hf p hp} =
      Ideal.span {scalarPointGerm V hV s hs p hp ^ m}) :
    ∃ (W : Set X) (a u : X → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u W ∧
      (∀ x, a x ≠ 0) ∧ (∀ x, u x = a x * s x) ∧
      (∀ x ∈ W, u x ^ m = f x) ∧ (∀ x, u x = 0 ↔ s x = 0) := by
  have hfactorIdeal : Ideal.span {scalarPointGerm V hV f hf p hp} =
      Ideal.span {scalarPointGerm V hV (fun x => s x ^ m) (hs.pow m) p hp} := by
    rw [scalarPointGerm_pow]
    exact hideal
  obtain ⟨U, h, hU, hpU, hUV, hh, hhne, hfactor⟩ :=
    exists_local_unit_factor_of_pointIdeal_eq f (fun x => s x ^ m) V hV
      hf (hs.pow m) p hp hfactorIdeal
  obtain ⟨W, a, u, hW, hpW, hWU, ha, hu, hane, hueq, hupow, huzero⟩ :=
    exists_local_defining_root_of_unitFactorization f h s U hU hh (hs.mono hUV)
      p hpU (hhne p hpU) m hm hfactor
  exact ⟨W, a, u, hW, hpW, hWU.trans hUV, ha, hu, hane, hueq, hupow, huzero⟩

/-- Multiplying a local generator by a nonvanishing holomorphic function
preserves its ACTUAL principal point ideal at every point of the domain. -/
public theorem pointIdeal_mul_nonvanishing
    (V : Set X) (hV : IsOpen V) (a s u : X → ℂ)
    (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a V)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ s V)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u V)
    (heq : ∀ x ∈ V, u x = a x * s x)
    (p : X) (hp : p ∈ V) (hane : a p ≠ 0) :
    Ideal.span {scalarPointGerm V hV u hu p hp} =
      Ideal.span {scalarPointGerm V hV s hs p hp} := by
  have heqg : scalarPointGerm V hV u hu p hp =
      scalarPointGerm V hV a ha p hp * scalarPointGerm V hV s hs p hp := by
    rw [← scalarPointGerm_mul]
    apply scalarPointGerm_eq_of_eventuallyEq
    filter_upwards [hV.mem_nhds hp] with x hx
    exact heq x hx
  have hau : IsUnit (scalarPointGerm V hV a ha p hp) := by
    apply isUnit_holomorphicAlong_of_value_ne_zero
    exact hane
  obtain ⟨e, he⟩ := hau
  rw [heqg, ← he]
  exact span_singleton_mul_unit e _

end

end Ueda.Main
