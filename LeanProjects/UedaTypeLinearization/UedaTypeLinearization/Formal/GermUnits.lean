module

public import UedaTypeLinearization.FormalUnnormalizedAssembly

/-! Locally represented families of actual holomorphic unit germs map
to units in the genuine formal completion. Local analytic unit factors,
including their inverses, supply all quotient levels compatibly. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

structure GermUnitFamily (C : Set X) (U : Opens C) where
  value : ∀ p : U, (HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X))ˣ
  locally_represented : ∀ p : U, ∃ (B : Set X) (hB : IsOpen B), (p.val : X) ∈ B ∧
    ∃ (a : X → ℂ) (ha : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a B),
      (∀ x ∈ B, a x ≠ 0) ∧ ∀ (q : U) (hq : (q.val : X) ∈ B),
        (value q : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X)) =
          Main.scalarPointGerm B hB a ha q.val hq

namespace GermUnitFamily
variable {C : Set X} {U V : Opens C} (F : GermUnitFamily (E := E) C U)

def inverse : GermUnitFamily (E := E) C U where
  value p := (F.value p)⁻¹
  locally_represented := by
    intro p
    obtain ⟨B, hB, hpB, a, ha, hne, hrep⟩ := F.locally_represented p
    refine ⟨B, hB, hpB, fun x => (a x)⁻¹, ha.inv₀ hne,
      (fun x hx => inv_ne_zero (hne x hx)), ?_⟩
    intro q hq
    let b := Main.scalarPointGerm B hB (fun x => (a x)⁻¹) (ha.inv₀ hne) q.val hq
    have hm : (F.value q : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X)) * b = 1 := by
      rw [hrep q hq]
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      change ∀ᶠ x in 𝓝ˢ ({(q.val : X)} : Set X), a x * (a x)⁻¹ = 1
      rw [nhdsSet_singleton]
      filter_upwards [hB.mem_nhds hq] with x hx
      exact mul_inv_cancel₀ (hne x hx)
    calc
      (↑((F.value q)⁻¹) : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X)) =
          (↑((F.value q)⁻¹) : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X)) *
            ((F.value q : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X)) * b) := by rw [hm, mul_one]
      _ = b := by rw [← mul_assoc, Units.inv_mul (F.value q), one_mul]

def restrict (i : V ⟶ U) : GermUnitFamily (E := E) C V where
  value p := F.value ⟨p.val, i.le p.property⟩
  locally_represented := by
    intro p
    obtain ⟨B, hB, hpB, a, ha, hne, hrep⟩ := F.locally_represented ⟨p.val, i.le p.property⟩
    exact ⟨B, hB, hpB, a, ha, hne, fun q hq => hrep ⟨q.val, i.le q.property⟩ hq⟩

def jet (n : ℕ) : Section (E := E) C n U :=
  ⟨fun p => Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)), by
    intro p
    obtain ⟨B, hB, hpB, a, ha, hne, hrep⟩ := F.locally_represented p
    let V := U ⊓ Conormal.centerOpen C B hB
    let A : Representative (E := E) C V := {
      domain := B
      isOpen := hB
      contains q := q.property.2
      func := a
      holomorphic := ha
    }
    refine ⟨V, ⟨p.property, hpB⟩, homOfLE inf_le_left, A, ?_⟩
    funext q
    exact congrArg (Ideal.Quotient.mk _) (hrep ⟨q.val, q.property.1⟩ q.property.2).symm⟩

def toCompletion : Completion (E := E) C U :=
  ⟨F.jet, fun _ _ _ => rfl⟩

def toCompletionUnit : (Completion (E := E) C U)ˣ where
  val := F.toCompletion
  inv := F.inverse.toCompletion
  val_inv := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    change Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)) *
      Ideal.Quotient.mk _ (↑((F.value p)⁻¹) : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)) = 1
    rw [← map_mul, Units.mul_inv (F.value p), map_one]
  inv_val := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    change Ideal.Quotient.mk _ (↑((F.value p)⁻¹) : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)) *
      Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)) = 1
    rw [← map_mul, Units.inv_mul (F.value p), map_one]

theorem unitJetAt_toCompletionUnit (n : ℕ) (p : U) :
    unitJetAt F.toCompletionUnit n p =
      Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, E) ({(p.val : X)} : Set X)) := rfl

end GermUnitFamily
end
end Ueda.Formal
