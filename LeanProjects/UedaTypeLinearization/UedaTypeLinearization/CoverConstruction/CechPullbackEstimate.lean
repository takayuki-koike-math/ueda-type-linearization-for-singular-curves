module

public import UedaTypeLinearization.CoverConstruction.ScalarCechBounds

/-! Quantitative descent along a surjective holomorphic map, with an actual
refining cover. The smooth uniform coercive estimate is a named, unproved
specialized literature input; the singular transfer below is proved here.
No normalization, Picard group or distance comparison is assumed to have
been constructed by this file. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Strong form of a bound: every primitive is bounded. In the smooth
nontrivial flat case this is the specialized uniform Ueda estimate.
It is intentionally not a member of the accepted background register. -/
def FunctionCechCoercive (C : Set X) (V : J → Set X)
    (τ : J → J → X → ℂ) (K : ℝ) : Prop :=
  ∀ (a : J → X → ℂ),
    (∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (C ∩ V j) (a j)) →
    ∀ B : ℝ, 0 ≤ B →
      (∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x * a k x - a j x‖ ≤ B) →
      ∀ j x, x ∈ C ∩ V j → ‖a j x‖ ≤ K * B

theorem FunctionCechCoercive.estimate {C : Set X} {V : J → Set X}
    {τ : J → J → X → ℂ} {K : ℝ} (h : FunctionCechCoercive (E := E) C V τ K) :
    FunctionCechEstimate (E := E) C V τ K := by
  intro g B hB hg ha
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, ha, h a ha.1 B hB ?_⟩
  intro j k x hxj hxk
  rw [ha.2 j k x hxj hxk]
  exact hg j k x hxj hxk

variable {F Y L : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

theorem locallyHolomorphic_comp {S : Set X} {U : Set Y} {a : X → ℂ}
    (ha : LocallyHolomorphicOnSubset 𝓘(ℂ, E) S a)
    (p : Y → X) (hp : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (hmap : MapsTo p U S) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, F) U (fun y => a (p y)) := by
  intro y hy
  obtain ⟨W, hW, hyW, f, hf, he⟩ := ha (p y) (hmap hy)
  refine ⟨p ⁻¹' W, hW.preimage hp.continuous, hyW, fun z => f (p z),
    hf.comp hp.contMDiffOn (fun _ hz => hz), ?_⟩
  intro z hz
  exact he ⟨hmap hz.1, hz.2⟩

/-- Concrete geometric data for pullback and refinement. No estimate occurs
in this record. Y is the whole smooth source (e.g. a normalization). -/
structure HolomorphicCoverPullback (C : Set X) (V : J → Set X) where
  map : Y → X
  holomorphic : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ map
  image_center : ∀ y, map y ∈ C
  onto_center : ∀ x ∈ C, ∃ y, map y = x
  domain : L → Set Y
  isOpen : ∀ l, IsOpen (domain l)
  covers : ∀ y, ∃ l, y ∈ domain l
  index : L → J
  subordinate : ∀ l y, y ∈ domain l → map y ∈ V (index l)

namespace HolomorphicCoverPullback
variable {C : Set X} {V : J → Set X}
  (P : HolomorphicCoverPullback (E := E) (F := F) (Y := Y) (L := L) C V)

def transition (τ : J → J → X → ℂ) : L → L → Y → ℂ :=
  fun l m y => τ (P.index l) (P.index m) (P.map y)

theorem pullback_holomorphic (a : J → X → ℂ)
    (ha : ∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, E) (C ∩ V j) (a j)) :
    ∀ l, LocallyHolomorphicOnSubset 𝓘(ℂ, F) (Set.univ ∩ P.domain l)
      (fun y => a (P.index l) (P.map y)) := by
  intro l
  exact locallyHolomorphic_comp (ha (P.index l)) P.map P.holomorphic
    (fun y hy => ⟨P.image_center y, P.subordinate l y hy.2⟩)

/-- The extra +1 is proved by comparing a chosen chart with one chart in
the pullback refinement. It is not dropped when covers differ. -/
theorem coercive_transfer (τ : J → J → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (A : ℝ)
    (hsource : FunctionCechCoercive (E := F) Set.univ P.domain (P.transition τ) A) :
    FunctionCechCoercive (E := E) C V τ (A + 1) := by
  intro a ha B hB hδ j x hx
  have hpull : ∀ l y, y ∈ Set.univ ∩ P.domain l →
      ‖a (P.index l) (P.map y)‖ ≤ A * B := by
    apply hsource _ (P.pullback_holomorphic a ha) B hB
    intro l m y hyl hym
    exact hδ (P.index l) (P.index m) (P.map y)
      ⟨P.image_center y, P.subordinate l y hyl.2⟩
      ⟨P.image_center y, P.subordinate m y hym.2⟩
  obtain ⟨y, hy⟩ := P.onto_center x hx.1
  obtain ⟨l, hl⟩ := P.covers y
  have hxk : x ∈ C ∩ V (P.index l) :=
    ⟨hx.1, hy ▸ P.subordinate l y hl⟩
  have hδbound := hδ j (P.index l) x hx hxk
  have hb := hpull l y ⟨mem_univ _, hl⟩
  rw [hy] at hb
  calc
    ‖a j x‖ = ‖τ j (P.index l) x * a (P.index l) x -
        (τ j (P.index l) x * a (P.index l) x - a j x)‖ := by congr 1; ring
    _ ≤ ‖τ j (P.index l) x * a (P.index l) x‖ +
        ‖τ j (P.index l) x * a (P.index l) x - a j x‖ := norm_sub_le _ _
    _ = ‖a (P.index l) x‖ +
        ‖τ j (P.index l) x * a (P.index l) x - a j x‖ := by
      rw [norm_mul, hunit j (P.index l) x hx hxk, one_mul]
    _ ≤ A * B + B := add_le_add hb hδbound
    _ = (A + 1) * B := by ring

/-- K_T = K_Y/c + R, where d_Y >= c*d_T and d_T <= R.
The same constant works for every parameter satisfying these bounds. -/
theorem metric_transfer (τ : J → J → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (KY c R dT dY : ℝ) (hKY : 0 ≤ KY) (hc : 0 < c) (hdT : 0 < dT)
    (hlower : c * dT ≤ dY) (hupper : dT ≤ R)
    (hsource : FunctionCechCoercive (E := F) Set.univ P.domain
      (P.transition τ) (KY / dY)) :
    FunctionCechCoercive (E := E) C V τ ((KY / c + R) / dT) := by
  have hdY : 0 < dY := lt_of_lt_of_le (mul_pos hc hdT) hlower
  have hbound : KY / dY + 1 ≤ (KY / c + R) / dT := by
    calc
      KY / dY + 1 ≤ KY / (c * dT) + R / dT := add_le_add
        (div_le_div_of_nonneg_left hKY (mul_pos hc hdT) hlower)
        ((le_div_iff₀ hdT).mpr (by simpa using hupper))
      _ = (KY / c + R) / dT := by rw [add_div, div_div]
  intro a ha B hB hδ j x hx
  exact (P.coercive_transfer τ hunit (KY / dY) hsource a ha B hB hδ j x hx).trans
    (mul_le_mul_of_nonneg_right hbound hB)

theorem function_estimate_transfer (τ : J → J → X → ℂ)
    (hunit : ∀ j k x, x ∈ C ∩ V j → x ∈ C ∩ V k → ‖τ j k x‖ = 1)
    (KY c R dT dY : ℝ) (hKY : 0 ≤ KY) (hc : 0 < c) (hdT : 0 < dT)
    (hlower : c * dT ≤ dY) (hupper : dT ≤ R)
    (hsource : FunctionCechCoercive (E := F) Set.univ P.domain
      (P.transition τ) (KY / dY)) :
    FunctionCechEstimate (E := E) C V τ ((KY / c + R) / dT) :=
  (P.metric_transfer τ hunit KY c R dT dY hKY hc hdT hlower hupper hsource).estimate

end HolomorphicCoverPullback
end
end Ueda
