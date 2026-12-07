module
public import UedaTypeLinearization.Background.AnalyticGermNoetherian

/-! Translated actual convergent germs, and a finite tuple's least-order
nonzero member. These are used to prove uniform one-variable relations. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

def coefficientGermAt (f : ℂ → ℂ) (p : ℂ) (hf : AnalyticAt ℂ f p) : AnalyticCoefficientGerm :=
  AnalyticCoefficientGerm.ofFun (fun z => f (z + p))
    (hf.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p))

@[simp] theorem coefficientGermAt_value (f : ℂ → ℂ) (p : ℂ) (hf : AnalyticAt ℂ f p) :
    AnalyticCoefficientGerm.value (coefficientGermAt f p hf) = f p := by
  simp [coefficientGermAt]

theorem coefficientGermAt_congr {f g : ℂ → ℂ} {p : ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (he : f =ᶠ[𝓝 p] g) :
    coefficientGermAt f p hf = coefficientGermAt g p hg := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact he.comp_tendsto (by simpa only [id_eq, zero_add] using
    (continuousAt_id.add_const p).tendsto (x := (0 : ℂ)))

@[simp] theorem coefficientGermAt_zero_center (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    coefficientGermAt f 0 hf = AnalyticCoefficientGerm.ofFun f hf := by
  apply Subtype.ext
  simp only [coefficientGermAt, add_zero]

@[simp] theorem coefficientGermAt_mul (f g : ℂ → ℂ) (p : ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    coefficientGermAt (fun z => f z * g z) p (hf.mul hg) =
      coefficientGermAt f p hf * coefficientGermAt g p hg := rfl

@[simp] theorem coefficientGermAt_const (c p : ℂ) :
    coefficientGermAt (fun _ => c) p analyticAt_const =
      AnalyticCoefficientGerm.ofFun (fun _ => c) analyticAt_const := rfl

theorem least_order_member {ι : Type} (f : ι → AnalyticCoefficientGerm)
    (hn : ∃ i, f i ≠ 0) : ∃ k, f k ≠ 0 ∧ ∀ i, f k ∣ f i := by
  classical
  have ex : ∃ n : ℕ, ∃ (i : ι) (u : AnalyticCoefficientGermˣ),
      f i = AnalyticCoefficientGerm.parameter ^ n * u := by
    obtain ⟨i, hi⟩ := hn
    obtain ⟨n, u, he⟩ := AnalyticCoefficientGerm.exists_parameter_pow_mul_unit (f i) hi
    exact ⟨n, i, u, he⟩
  obtain ⟨k, u, hk⟩ := Nat.find_spec ex
  have hk0 : f k ≠ 0 := by
    rw [hk]
    exact mul_ne_zero (pow_ne_zero _ AnalyticCoefficientGerm.parameter_ne_zero) u.ne_zero
  refine ⟨k, hk0, ?_⟩
  intro i
  by_cases hi : f i = 0
  · rw [hi]; exact dvd_zero _
  obtain ⟨n, v, he⟩ := AnalyticCoefficientGerm.exists_parameter_pow_mul_unit (f i) hi
  have hmn : Nat.find ex ≤ n := Nat.find_min' ex ⟨i, v, he⟩
  rw [hk, he]
  exact (associated_mul_unit_right (AnalyticCoefficientGerm.parameter ^ Nat.find ex) _ u.isUnit).dvd_iff_dvd_left.mp
    ((pow_dvd_pow _ hmn).trans (dvd_mul_right _ _))

theorem coefficientGermAt_sum {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (p : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) (hs : AnalyticAt ℂ (fun z => ∑ i, f i z) p) :
    coefficientGermAt (fun z => ∑ i, f i z) p hs = ∑ i, coefficientGermAt (f i) p (hf i) := by
  apply Subtype.ext
  rw [show (∑ i, coefficientGermAt (f i) p (hf i)).val =
    ∑ i, (coefficientGermAt (f i) p (hf i)).val from
      map_sum analyticCoefficientSubring.subtype _ _]
  change Germ.coeRingHom (𝓝 (0 : ℂ)) (fun z => ∑ i, f i (z + p)) =
    ∑ i, Germ.coeRingHom (𝓝 (0 : ℂ)) (fun z => f i (z + p))
  have he : (fun z => ∑ i, f i (z + p)) = ∑ i, (fun z => f i (z + p)) := by
    funext z; simp only [Finset.sum_apply]
  rw [he, map_sum]

end
end Ueda.Oka
