module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.Fintype.Pigeonhole

/-! Finite fibers force periodicity of a lifted invariant map. This supplies
finite monodromy without assuming a classification of punctured-disc covers. -/
@[expose] public section
open Set Function
namespace Ueda.Normalization
noncomputable section
variable {A E X : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]

theorem periodic_lift_of_finite_fibre [PreconnectedSpace A]
    (p : E → X) (cov : IsCoveringMap p)
    (f : A → X) (L : A → E) (hL : Continuous L) (hlift : p ∘ L = f)
    (τ : A ≃ₜ A) (hinv : ∀ x, f (τ x) = f x)
    (a : A) (hfinite : (p ⁻¹' {f a}).Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ x, L (τ^[k] x) = L x := by
  have hiter (n : ℕ) (x : A) : f (τ^[n] x) = f x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hinv, ih]
  let g : ℕ → p ⁻¹' {f a} := fun n =>
    ⟨L (τ^[n] a), by
      change p (L (τ^[n] a)) = f a
      rw [← Function.comp_apply (f := p) (g := L), hlift, hiter]⟩
  letI := hfinite.fintype
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hex : ∃ m n : ℕ, m < n ∧ L (τ^[m] a) = L (τ^[n] a) := by
    have he' : L (τ^[m] a) = L (τ^[n] a) := congrArg Subtype.val he
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact ⟨m, n, hmn, he'⟩
    · exact ⟨n, m, hnm, he'.symm⟩
  obtain ⟨m, n, hmn, he⟩ := hex
  have hbase (j : ℕ) : p ∘ (L ∘ τ^[j]) = f := by
    funext x
    change p (L (τ^[j] x)) = f x
    rw [← Function.comp_apply (f := p) (g := L), hlift, hiter]
  have heq : L ∘ τ^[m] = L ∘ τ^[n] :=
    cov.eq_of_comp_eq (hL.comp (τ.continuous.iterate m))
      (hL.comp (τ.continuous.iterate n)) ((hbase m).trans (hbase n).symm) a he
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := τ.surjective.iterate m x
  have h := congrFun heq y
  change L (τ^[m] y) = L (τ^[n] y) at h
  rw [hy, show n = (n - m) + m by omega, Function.iterate_add_apply, hy] at h
  exact h.symm

theorem periodic_lift_on_of_finite_fibre [PreconnectedSpace A]
    (p : E → X) (S : Set X) (cov : IsCoveringMapOn p S)
    (f : A → X) (L : A → E) (hL : Continuous L) (hlift : p ∘ L = f)
    (himage : ∀ x, f x ∈ S) (τ : A ≃ₜ A) (hinv : ∀ x, f (τ x) = f x)
    (a : A) (hfinite : (p ⁻¹' {f a}).Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ x, L (τ^[k] x) = L x := by
  let f' : A → S := fun x => ⟨f x, himage x⟩
  let L' : A → p ⁻¹' S := fun x => ⟨L x, by
    change p (L x) ∈ S
    rw [← Function.comp_apply (f := p) (g := L), hlift]
    exact himage x⟩
  let p' : p ⁻¹' S → S := S.restrictPreimage p
  have hL' : Continuous L' := hL.subtype_mk _
  have hlift' : p' ∘ L' = f' := by
    funext x
    exact Subtype.ext (congrFun hlift x)
  have hfinite' : (p' ⁻¹' {f' a}).Finite := by
    let i : (p' ⁻¹' {f' a}) → p ⁻¹' {f a} := fun z =>
      ⟨z.val.val, congrArg Subtype.val (show p' z.val = f' a from z.property)⟩
    have hi : Function.Injective i := by
      intro x y h
      have he : x.val.val = y.val.val := congrArg (fun z : p ⁻¹' {f a} => z.val) h
      exact Subtype.ext (Subtype.ext he)
    letI := hfinite.fintype
    letI : Finite (p' ⁻¹' {f' a}) := Finite.of_injective i hi
    exact Set.toFinite _
  obtain ⟨k, hk, hper⟩ := periodic_lift_of_finite_fibre p'
    cov.isCoveringMap_restrictPreimage f' L' hL' hlift' τ
    (fun x => Subtype.ext (hinv x)) a hfinite'
  exact ⟨k, hk, fun x => congrArg Subtype.val (hper x)⟩

end
end Ueda.Normalization
