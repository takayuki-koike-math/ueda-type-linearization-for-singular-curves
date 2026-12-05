module

public import UedaTypeLinearization.Main.PrincipalUnits
public import UedaTypeLinearization.Main.ThinCancellation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Separation.Basic

/-!
# Locally constant roots-of-unity transitions on full overlaps

Status: UNCOMPILED proof scripts.

The quotients are not defined by pointwise division at the centre. Equal
principal point ideals first provide local holomorphic unit ratios.
Cancellation off the thin centre, continuity, and finiteness of the set
of m-th roots of unity give local constant ratios. Uniqueness on nonempty
open intersections glues them to a transition on the whole overlap.

There is no assumption of connected overlaps. Accordingly the output is
a locally constant FUNCTION, not one constant for each possibly
disconnected overlap. Comparison with a separately prescribed flat
structure is not claimed in this file.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Finiteness is derived from the nonzero polynomial X^m-1. -/
public theorem finite_complex_roots_of_unity (m : ℕ) (hm : 0 < m) :
    ({z : ℂ | z ^ m = 1} : Set ℂ).Finite := by
  classical
  let Q : Polynomial ℂ := Polynomial.X ^ m - 1
  have hQ : Q ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [Q, Nat.ne_of_gt hm] at hv
  apply Q.roots.toFinset.finite_toSet.subset
  intro z hz
  change z ∈ Q.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
  change Q.eval z = 0
  simpa [Q] using sub_eq_zero.mpr hz

public theorem norm_eq_one_of_root_of_unity
    (z : ℂ) (m : ℕ) (hm : 0 < m) (hz : z ^ m = 1) : ‖z‖ = 1 := by
  have hnorm : ‖z‖ ^ m = (1 : ℝ) ^ m := by
    simpa only [norm_pow, norm_one, one_pow] using congrArg norm hz
  exact (pow_left_inj₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)
    (Nat.ne_of_gt hm)).mp hnorm

variable {E X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Equal powers and equal generator ideals give a constant ratio on a
smaller open neighbourhood, including the base point if it is on Z. -/
public theorem exists_local_constant_root_ratio
    (Z V : Set X) (hthin : interior Z = ∅) (hV : IsOpen V)
    (u v : X → ℂ)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u V)
    (hv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ v V)
    (m : ℕ) (hm : 0 < m)
    (hvne : ∀ x ∈ V, x ∉ Z → v x ≠ 0)
    (hpowers : ∀ x ∈ V, u x ^ m = v x ^ m)
    (p : X) (hp : p ∈ V)
    (hideal : Ideal.span {scalarPointGerm V hV u hu p hp} =
      Ideal.span {scalarPointGerm V hV v hv p hp}) :
    ∃ (W : Set X) (c : ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      c ^ m = 1 ∧ (∀ x ∈ W, u x = c * v x) := by
  obtain ⟨U, a, hU, hpU, hUV, ha, _hane, hua⟩ :=
    exists_local_unit_factor_of_pointIdeal_eq u v V hV hu hv p hp hideal
  have hapow : ∀ x ∈ U, a x ^ m = 1 :=
    transition_pow_eq_one_of_equal_powers Z U hthin hU a u v ha.continuousOn m
      (fun x hx hxZ => hvne x (hUV hx) hxZ) hua
      (fun x hx => hpowers x (hUV hx))
  let R : Set ℂ := {z | z ^ m = 1}
  have hR : R.Finite := finite_complex_roots_of_unity m hm
  obtain ⟨O, hO, hOR⟩ := isOpen_inter_eq_singleton_of_mem_discrete
    hR.isDiscrete (show a p ∈ R from hapow p hpU)
  have hpO : a p ∈ O := by
    have h : a p ∈ O ∩ R := by rw [hOR]; exact mem_singleton _
    exact h.1
  let W : Set X := U ∩ a ⁻¹' O
  have hW : IsOpen W := ha.continuousOn.isOpen_inter_preimage hU hO
  refine ⟨W, a p, hW, ⟨hpU, hpO⟩, inter_subset_left.trans hUV, hapow p hpU, ?_⟩
  intro x hx
  have hax : a x = a p := by
    have h : a x ∈ O ∩ R := ⟨hx.2, hapow x hx.1⟩
    rw [hOR] at h
    exact mem_singleton_iff.mp h
  rw [hua x hx.1, hax]

/-- Construct a root-of-unity transition on the actual full open overlap.
Its local constancy and transition equation are both outputs. -/
public theorem exists_root_transition_of_pointIdeals
    (Z V : Set X) (hthin : interior Z = ∅) (hV : IsOpen V)
    (u v : X → ℂ)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ u V)
    (hv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ v V)
    (m : ℕ) (hm : 0 < m)
    (hvne : ∀ x ∈ V, x ∉ Z → v x ≠ 0)
    (hpowers : ∀ x ∈ V, u x ^ m = v x ^ m)
    (hideals : ∀ p (hp : p ∈ V),
      Ideal.span {scalarPointGerm V hV u hu p hp} =
        Ideal.span {scalarPointGerm V hV v hv p hp}) :
    ∃ t : X → ℂ,
      IsLocallyConstant (fun x : V => t x) ∧
      (∀ x ∈ V, t x ^ m = 1) ∧ (∀ x ∈ V, u x = t x * v x) := by
  classical
  have hlocal : ∀ p : V, ∃ (W : Set X) (c : ℂ),
      IsOpen W ∧ (p : X) ∈ W ∧ W ⊆ V ∧ c ^ m = 1 ∧
        (∀ x ∈ W, u x = c * v x) := by
    intro p
    exact exists_local_constant_root_ratio Z V hthin hV u v hu hv m hm
      hvne hpowers p p.property (hideals p p.property)
  choose W c hW hpW hWV hcm huc using hlocal
  let t : X → ℂ := fun x => if hx : x ∈ V then c ⟨x, hx⟩ else 1
  have hteq : ∀ p : V, ∀ x ∈ W p, t x = c p := by
    intro p x hx
    let q : V := ⟨x, hWV p hx⟩
    have hc : c q = c p := by
      apply constant_ratio_unique_on_open Z (W q ∩ W p) hthin
        ((hW q).inter (hW p)) ⟨x, hpW q, hx⟩ v
        (fun y hy hyZ => hvne y (hWV p hy.2) hyZ) (c q) (c p)
      intro y hy
      exact (huc q y hy.1).symm.trans (huc p y hy.2)
    simpa only [t, dif_pos (hWV p hx), q] using hc
  refine ⟨t, ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro p
    refine ⟨Subtype.val ⁻¹' W p, (hW p).preimage continuous_subtype_val, hpW p, ?_⟩
    intro q hq
    exact (hteq p q hq).trans (hteq p p (hpW p)).symm
  · intro x hx
    simpa only [t, dif_pos hx] using hcm ⟨x, hx⟩
  · intro x hx
    simpa only [t, dif_pos hx] using huc ⟨x, hx⟩ x (hpW ⟨x, hx⟩)

/-- Locally constant overlap functions are continuous on the underlying
open overlap. The function outside that overlap remains arbitrary. -/
public theorem continuousOn_of_locallyConstant_restriction
    (V : Set X) (t : X → ℂ)
    (ht : IsLocallyConstant (fun x : V => t x)) : ContinuousOn t V :=
  continuousOn_iff_continuous_domRestrict.mpr ht.continuous

/-- Transition functions constructed independently on ordered pairs have
the diagonal law. Equality on Z is not obtained by dividing by u on Z. -/
public theorem root_transition_diagonal
    (Z V : Set X) (hthin : interior Z = ∅) (hV : IsOpen V)
    (t u : X → ℂ) (ht : ContinuousOn t V)
    (hune : ∀ x ∈ V, x ∉ Z → u x ≠ 0)
    (heq : ∀ x ∈ V, u x = t x * u x) : ∀ x ∈ V, t x = 1 := by
  apply continuousOn_mul_cancel_off_empty_interior Z V hthin hV
    t (fun _ => 1) u ht continuousOn_const hune
  intro x hx
  simpa only [one_mul] using (heq x hx).symm

/-- The full triple-overlap cocycle law follows by cancellation and
continuity, rather than being a new assumption of the reverse theorem. -/
public theorem root_transition_cocycle
    (Z V : Set X) (hthin : interior Z = ∅) (hV : IsOpen V)
    (t₁₂ t₂₃ t₁₃ u₁ u₂ u₃ : X → ℂ)
    (h₁₂ : ContinuousOn t₁₂ V) (h₂₃ : ContinuousOn t₂₃ V) (h₁₃ : ContinuousOn t₁₃ V)
    (hune : ∀ x ∈ V, x ∉ Z → u₃ x ≠ 0)
    (he₁₂ : ∀ x ∈ V, u₁ x = t₁₂ x * u₂ x)
    (he₂₃ : ∀ x ∈ V, u₂ x = t₂₃ x * u₃ x)
    (he₁₃ : ∀ x ∈ V, u₁ x = t₁₃ x * u₃ x) :
    ∀ x ∈ V, t₁₂ x * t₂₃ x = t₁₃ x := by
  apply continuousOn_mul_cancel_off_empty_interior Z V hthin hV
    (fun x => t₁₂ x * t₂₃ x) t₁₃ u₃ (h₁₂.mul h₂₃) h₁₃ hune
  intro x hx
  calc
    (t₁₂ x * t₂₃ x) * u₃ x = t₁₂ x * (t₂₃ x * u₃ x) := mul_assoc _ _ _
    _ = t₁₂ x * u₂ x := by rw [← he₂₃ x hx]
    _ = u₁ x := (he₁₂ x hx).symm
    _ = t₁₃ x * u₃ x := he₁₃ x hx

end

end Ueda.Main
