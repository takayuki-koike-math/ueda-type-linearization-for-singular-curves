module

public import UedaTypeLinearization.ConnectedSmallDivisorAssembly

/-! Ordinary ambient Montel is the only new analytic background here.
Normal families on the singular centre are DERIVED using the bounded
same-domain extensions already constructed in the preceding rounds. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

def CoverMontel (C : Set X) (V : J → Set X) : Prop :=
  ∀ f : ℕ → J → X → ℂ,
    (∀ n j, LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V j) (f n j)) →
    ∀ M : ℝ, 0 ≤ M → (∀ n j x, x ∈ C ∩ V j → ‖f n j x‖ ≤ M) →
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ a : J → X → ℂ,
      (∀ j, LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V j) (a j)) ∧
      ∀ j K, IsCompact K → K ⊆ C ∩ V j → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ K, ‖f (s n) j x - a j x‖ ≤ ε

namespace Background
/-- Classical Montel theorem on finitely many relatively compact surface
domains. ANNS III.1, Montel; also III.2.166 and its cited references.
There is no Cech equation, singular centre or estimate constant here. -/
def SurfaceMontel (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] : Prop :=
  ∀ (J : Type) [Fintype J] (V : J → Set X), (∀ j, IsOpen (V j)) →
    (∀ j, IsCompact (closure (V j))) → ∀ f : ℕ → J → X → ℂ,
    (∀ n j, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f n j) (V j)) →
    ∀ M : ℝ, 0 ≤ M → (∀ n j x, x ∈ V j → ‖f n j x‖ ≤ M) →
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ a : J → X → ℂ,
      (∀ j, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (a j) (V j)) ∧
      ∀ j K, IsCompact K → K ⊆ V j → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ K, ‖f (s n) j x - a j x‖ ≤ ε
end Background

theorem coverMontel_of_bounded_extension [Fintype J]
    (hMontel : Background.SurfaceMontel X) (C : Set X) (V : J → Set X)
    (hV : ∀ j, IsOpen (V j)) (hcompact : ∀ j, IsCompact (closure (V j)))
    (D : ℝ) (hD : 0 ≤ D)
    (hext : ∀ j, ScalarBoundedHolomorphicExtension 𝓘(ℂ, ℂ × ℂ) (C ∩ V j) (V j) D) :
    CoverMontel C V := by
  intro f hf M hM hb
  choose F hF he hn using fun n j => (hext j).extend (f n j) (hf n j) M hM (hb n j)
  obtain ⟨s, hs, a, ha, hlim⟩ := hMontel J V hV hcompact F hF (D * M) (mul_nonneg hD hM) hn
  refine ⟨s, hs, a, ?_, ?_⟩
  · intro j x hx
    exact ⟨V j, hV j, hx.2, a j, ha j, fun _ _ => rfl⟩
  · intro j K hK hKV ε hε
    filter_upwards [hlim j K hK (hKV.trans inter_subset_right) ε hε] with n hn
    intro x hx
    rw [← he (s n) j (hKV hx)]
    exact hn x hx

end
end Ueda
