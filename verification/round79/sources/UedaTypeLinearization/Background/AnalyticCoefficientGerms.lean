module
public import UedaTypeLinearization.LocalExtension.WeierstrassPreparationInput
public import Mathlib.Topology.Germ

/-! Actual convergent analytic function germs at zero, with their ring structure,
representatives, and evaluation. These are not formal power series. -/
@[expose] public section
open Set Filter
open scoped Topology
namespace Ueda.Extension
noncomputable section

def analyticCoefficientSubring : Subring (Germ (𝓝 (0 : ℂ)) ℂ) where
  carrier := {u | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : ℂ)) ℂ) = u}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro a ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro a b ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

abbrev AnalyticCoefficientGerm := ↥analyticCoefficientSubring

namespace AnalyticCoefficientGerm
def ofFun (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : AnalyticCoefficientGerm :=
  ⟨f, f, hf, rfl⟩

theorem ofFun_eq_iff (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ofFun f hf = ofFun g hg ↔ f =ᶠ[𝓝 (0 : ℂ)] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

def value : AnalyticCoefficientGerm →+* ℂ :=
  Germ.valueRingHom.comp analyticCoefficientSubring.subtype

@[simp] theorem value_ofFun (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    value (ofFun f hf) = f 0 := rfl

instance : Nontrivial AnalyticCoefficientGerm := value.domain_nontrivial

instance : CharZero AnalyticCoefficientGerm where
  cast_injective m n h := by
    have he : (m : ℂ) = (n : ℂ) := by simpa only [map_natCast] using congrArg value h
    exact Nat.cast_injective he

instance : NoZeroDivisors AnalyticCoefficientGerm where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩ hab
    have hz : ∀ᶠ x in 𝓝 (0 : ℂ), f x * g x = 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val hab)
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with hfz | hfn
    · left; apply Subtype.ext; exact Germ.coe_eq.mpr hfz
    · right; apply Subtype.ext; apply Germ.coe_eq.mpr
      apply hg.frequently_zero_iff_eventually_zero.mp
      apply Filter.Eventually.frequently
      filter_upwards [hz.filter_mono nhdsWithin_le_nhds, hfn] with x hx hfx
      exact (mul_eq_zero.mp hx).resolve_left hfx

instance : IsDomain AnalyticCoefficientGerm := NoZeroDivisors.to_isDomain _

def representative (a : AnalyticCoefficientGerm) : ℂ → ℂ := Classical.choose a.property
theorem representative_analytic (a : AnalyticCoefficientGerm) :
    AnalyticAt ℂ a.representative 0 := (Classical.choose_spec a.property).1
theorem representative_germ (a : AnalyticCoefficientGerm) :
    (a.representative : Germ (𝓝 (0 : ℂ)) ℂ) = a.val := (Classical.choose_spec a.property).2

theorem isUnit_iff_value_ne_zero (a : AnalyticCoefficientGerm) : IsUnit a ↔ value a ≠ 0 := by
  constructor
  · exact fun h => (h.map value).ne_zero
  · intro ha
    have hv : a.representative 0 ≠ 0 := by
      have he : value a = a.representative 0 := congrArg Germ.value a.representative_germ.symm
      rwa [he] at ha
    let b := ofFun (fun z => (a.representative z)⁻¹) (a.representative_analytic.inv hv)
    refine isUnit_iff_exists_inv.mpr ⟨b, ?_⟩
    apply Subtype.ext
    change a.val * ((fun z => (a.representative z)⁻¹) : Germ (𝓝 (0 : ℂ)) ℂ) = 1
    rw [← a.representative_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [a.representative_analytic.continuousAt.eventually_ne hv] with z hz
    exact mul_inv_cancel₀ hz

end AnalyticCoefficientGerm
end
end Ueda.Extension
