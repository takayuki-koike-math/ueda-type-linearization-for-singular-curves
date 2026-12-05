module

public import UedaTypeLinearization.Formal.ManuscriptFormalCondition

/-! The formal unit really is the completion of the original ambient
locally constant transition, at every order, not just its value on C. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem ambient_lc_eventually_constant {U : Set X} (hU : IsOpen U) (f : X → ℂ)
    (hlc : IsLocallyConstant (fun p : U => f p)) (p : X) (hp : p ∈ U) :
    f =ᶠ[𝓝 p] (fun _ => f p) := by
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp (hlc.isOpen_fiber (f p))
  have hpW : p ∈ W := by
    have h : (⟨p, hp⟩ : U) ∈ {q : U | f q = f p} := rfl
    rw [← he] at h
    exact h
  filter_upwards [hU.mem_nhds hp, hW.mem_nhds hpW] with q hqU hqW
  have h : (⟨q, hqU⟩ : U) ∈ (Subtype.val : U → X) ⁻¹' W := hqW
  rw [he] at h
  exact h

theorem ambient_lc_holomorphic {U : Set X} (hU : IsOpen U) (f : X → ℂ)
    (hlc : IsLocallyConstant (fun p : U => f p)) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f U := by
  intro p hp
  exact (contMDiffAt_const.congr_of_eventuallyEq
    (ambient_lc_eventually_constant hU f hlc p hp)).contMDiffWithinAt

theorem ambient_lc_germ {U : Set X} (hU : IsOpen U) (f : X → ℂ)
    (hlc : IsLocallyConstant (fun p : U => f p))
    (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f U) (p : X) (hp : p ∈ U) :
    Main.scalarPointGerm U hU f hf p hp =
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) (f p) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change f =ᶠ[𝓝ˢ ({p} : Set X)] (fun _ => f p)
  rw [nhdsSet_singleton]
  exact ambient_lc_eventually_constant hU f hlc p hp

theorem flat_transition_jet_is_ambient_germ (C : Set X) {J : Type}
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (t : Flat.Cocycle V)
    (j k : J) (n : ℕ) (p : ↥((flatOpens C V hV j) ⊓ (flatOpens C V hV k))) :
    unitJetAt (E := ℂ × ℂ) ((flatFormalCocycle C V hV (t.onCenter V C)).val j k) n p =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X) ^ (n + 1))
        (Main.scalarPointGerm (V j ∩ V k) ((hV j).inter (hV k)) (t.toComplex V j k)
          (ambient_lc_holomorphic ((hV j).inter (hV k)) _ (t.toComplex_locallyConstant V j k))
          (p.val : X) p.property) := by
  rw [ambient_lc_germ _ _ (t.toComplex_locallyConstant V j k)]
  rw [t.toComplex_on V j k (p.val : X) p.property.1 p.property.2]
  rfl

end
end Ueda.Formal
