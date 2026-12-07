module
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.GroupTheory.Finiteness

/-! The characters of a finitely generated discrete group embed as a
closed subgroup of a finite torus, with their actual compact-open
topology. Finite generation and the eventual map from curve cocycles
are not inferred from the definition of a character. -/
@[expose] public section
open Set Topology
namespace Ueda.Characters
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {A I : Type} [Group A] [TopologicalSpace A]

def evaluate (g : I → A) : PontryaginDual A →* (I → Circle) where
  toFun χ i := χ (g i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evaluate_continuous (g : I → A) : Continuous (evaluate g) := by
  apply continuous_pi
  intro i
  exact (continuous_eval_const (g i) : Continuous (fun χ : A →ₜ* Circle => χ (g i)))

theorem evaluate_injective (g : I → A) (hg : Subgroup.closure (Set.range g) = ⊤) :
    Function.Injective (evaluate g) := by
  intro χ ψ h
  have he : (χ : A →ₜ* Circle).toMonoidHom = (ψ : A →ₜ* Circle).toMonoidHom :=
    MonoidHom.eq_of_eqOn_dense hg (by rintro a ⟨i, rfl⟩; exact congrFun h i)
  exact PontryaginDual.ext (fun a => DFunLike.congr_fun he a)

theorem evaluate_isClosedEmbedding [DiscreteTopology A] (g : I → A)
    (hg : Subgroup.closure (Set.range g) = ⊤) : IsClosedEmbedding (evaluate g) :=
  (evaluate_continuous g).isClosedEmbedding (evaluate_injective g hg)

theorem finite_character_embedding [DiscreteTopology A] [Group.FG A] :
    ∃ (n : ℕ) (g : Fin n → A),
      Subgroup.closure (Set.range g) = ⊤ ∧ IsClosedEmbedding (evaluate g) := by
  classical
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG A
  let e := (Fintype.equivFin S).symm
  let g : Fin (Fintype.card S) → A := fun i => (e i).val
  have hg : Set.range g = (S : Set A) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hc : Subgroup.closure (Set.range g) = ⊤ := hg ▸ hS
  exact ⟨Fintype.card S, g, hc, evaluate_isClosedEmbedding g hc⟩

/-- A cover condition expressed by vanishing on specified subgroups is
closed in the character group, even for infinitely many conditions. -/
def annihilator (H : Set A) : Subgroup (PontryaginDual A) where
  carrier := {χ | ∀ a ∈ H, χ a = 1}
  one_mem' := by intro a ha; rfl
  mul_mem' := by intro χ ψ hχ hψ a ha; change χ a * ψ a = 1; rw [hχ a ha, hψ a ha, one_mul]
  inv_mem' := by intro χ hχ a ha; change (χ a)⁻¹ = 1; rw [hχ a ha, inv_one]

theorem annihilator_isClosed (H : Set A) : IsClosed (annihilator H : Set (PontryaginDual A)) := by
  change IsClosed {χ : PontryaginDual A | ∀ a ∈ H, χ a = 1}
  simp only [setOf_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const a : Continuous (fun χ : A →ₜ* Circle => χ a)) continuous_const

end
end Ueda.Characters
