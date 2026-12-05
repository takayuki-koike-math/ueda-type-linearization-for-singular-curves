module

public import UedaTypeLinearization.LinearConormalTaylor
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! The actual holomorphic local ring of the transverse complex line,
with derivatives independent of the chosen representative and genuine
pullback of ambient holomorphic point germs. -/

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Transverse
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev LocalRing := HolomorphicAlong 𝓘(ℂ) ({0} : Set ℂ)

def scalar : ℂ →+* LocalRing := holomorphicConstant 𝓘(ℂ) {0}

def coordinate : LocalRing := HolomorphicAlong.ofFun 𝓘(ℂ) id
  (.of_forall (fun _ => contMDiffAt_id))

def value : LocalRing →+* ℂ := holomorphicValue 𝓘(ℂ) 0 (by simp)

def ideal : Ideal LocalRing := RingHom.ker value

def germCoefficient (f : LocalRing) (n : ℕ) : ℂ :=
  f.val.liftOn (fun g => coefficient g n)
    (fun _ _ h => coefficient_congr (by simpa only [nhdsSet_singleton] using h) n)

@[simp] theorem germCoefficient_ofFun (f : ℂ → ℂ)
    (hf : ∀ᶠ z in 𝓝ˢ ({0} : Set ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z) (n : ℕ) :
    germCoefficient (HolomorphicAlong.ofFun 𝓘(ℂ) f hf) n = coefficient f n := rfl

theorem representative_analytic {f : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝ˢ ({0} : Set ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z) :
    AnalyticAt ℂ f 0 := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z := by
    simpa only [nhdsSet_singleton] using hf
  exact (show DifferentiableOn ℂ f {z | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z} from
    fun z hz => hz.contDiffAt.differentiableAt (by simp) |>.differentiableWithinAt).analyticAt h

def ofAnalytic (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : LocalRing :=
  HolomorphicAlong.ofFun 𝓘(ℂ) f (by
    simpa only [nhdsSet_singleton] using
      hf.eventually_analyticAt.mono (fun _ hz => hz.contDiffAt.contMDiffAt))

@[simp] theorem germCoefficient_ofAnalytic (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    germCoefficient (ofAnalytic f hf) n = coefficient f n := rfl

@[simp] theorem germCoefficient_zero (f : LocalRing) : germCoefficient f 0 = value f := by
  obtain ⟨g, hg, hh⟩ := f.property
  have he : f = HolomorphicAlong.ofFun 𝓘(ℂ) g hh := Subtype.ext hg.symm
  rw [he, germCoefficient_ofFun, coefficient_zero]
  rfl

@[simp] theorem value_coordinate : value coordinate = 0 := rfl
@[simp] theorem value_scalar (a : ℂ) : value (scalar a) = a := rfl

theorem coordinate_mem : coordinate ∈ ideal := rfl

@[simp] theorem germCoefficient_scalar (a : ℂ) (n : ℕ) :
    germCoefficient (scalar a) n = if n = 0 then a else 0 := by
  change coefficient (fun _ => a) n = _
  simp only [coefficient, iteratedDeriv_const]
  split_ifs with h <;> simp_all

@[simp] theorem germCoefficient_coordinate (n : ℕ) :
    germCoefficient coordinate n = if n = 1 then 1 else 0 := by
  change coefficient id n = _
  simp only [coefficient, iteratedDeriv_id]
  split_ifs with h <;> simp_all

section Pullback
variable {X E H : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {x : X} (γ : ℂ → X) (hzero : γ 0 = x)
  (hγ : ContMDiffAt 𝓘(ℂ) I ∞ γ 0)

def functionPullback : Germ (𝓝ˢ ({x} : Set X)) ℂ →+* Germ (𝓝ˢ ({0} : Set ℂ)) ℂ where
  toFun := Germ.map' (fun f => f ∘ γ) (fun _ _ hf =>
    hf.comp_tendsto (show Tendsto γ (𝓝ˢ ({0} : Set ℂ)) (𝓝ˢ ({x} : Set X)) by
      simpa only [nhdsSet_singleton, ← hzero] using hγ.continuousAt.tendsto))
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)
  map_mul' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)

def pointPullback : HolomorphicAlong I ({x} : Set X) →+* LocalRing where
  toFun g := ⟨functionPullback I γ hzero hγ g.val, by
    obtain ⟨f, hf, hh⟩ := g.property
    refine ⟨f ∘ γ, ?_, ?_⟩
    · rw [← hf]; rfl
    · have hfx : ContMDiffAt I 𝓘(ℂ) ∞ f x :=
        (show ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℂ) ∞ f y by
          simpa only [nhdsSet_singleton] using hh).self_of_nhds
      have hc : ContDiffAt ℂ 1 (f ∘ γ) 0 :=
        (hfx.comp_of_eq hγ hzero).contDiffAt.of_le (by simp)
      have he := hc.eventually (by simp)
      have ha : AnalyticAt ℂ (f ∘ γ) 0 :=
        (show DifferentiableOn ℂ (f ∘ γ) {z | ContDiffAt ℂ 1 (f ∘ γ) z} from
          fun z hz => ((show ContDiffAt ℂ 1 (f ∘ γ) z from hz).differentiableAt
            (by norm_num)).differentiableWithinAt).analyticAt he
      simpa only [nhdsSet_singleton] using
        ha.eventually_analyticAt.mono (fun _ hz => hz.contDiffAt.contMDiffAt)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Subtype.ext (map_add (functionPullback I γ hzero hγ) f.val g.val)
  map_mul' f g := Subtype.ext (map_mul (functionPullback I γ hzero hγ) f.val g.val)

@[simp] theorem pointPullback_scalar (a : ℂ) :
    pointPullback I γ hzero hγ (holomorphicConstant I {x} a) = scalar a := rfl

theorem pointPullback_value (f : HolomorphicAlong I ({x} : Set X)) :
    value (pointPullback I γ hzero hγ f) = holomorphicValue I x (by simp) f := by
  obtain ⟨g, hg, hh⟩ := f.property
  have he : f = HolomorphicAlong.ofFun I g hh := Subtype.ext hg.symm
  rw [he]
  change g (γ 0) = g x
  rw [hzero]

theorem pointPullback_mem {Z : Set X} (hx : x ∈ Z)
    (f : HolomorphicAlong I ({x} : Set X)) (hf : f ∈ centerStalkIdeal I Z x) :
    pointPullback I γ hzero hγ f ∈ ideal := by
  change value _ = 0
  rw [pointPullback_value]
  exact (mem_holomorphicVanishingIdeal I f).mp
    (centerStalkIdeal_le_maximal I Z x hx hf) x (by simp)

end Pullback
end
end Ueda.Transverse
