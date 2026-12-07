module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-! The homological step in the usual Cartan-B extension argument.
This module uses actual mathlib sheaf cohomology. It does not identify an
analytic ideal sheaf or assert its coherence, and therefore does not yet
replace the analytic C01 interface. No analytic theorem is assumed here. -/
@[expose] public section
universe w' w v u
namespace Ueda.Cartan
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- The actual positive-degree cohomology vanishing conclusion of theorem B,
for a specified sheaf. Being coherent on a Stein space is not encoded by
this definition: that geometric hypothesis must be supplied separately. -/
def PositiveCohomologyVanishes (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H F q)

theorem sections_surjective_of_H1_zero
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
    {T : C} (hT : Limits.IsTerminal T)
    [Subsingleton (Sheaf.H S.X₁ 1)] :
    Function.Surjective (S.g.hom.app (op T)) := by
  intro x
  exact Sheaf.H.longSequence_equiv₀_exact₃ hS hT x (Subsingleton.elim _ _)

theorem sections_surjective_of_positive_cohomology_vanishes
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
    {T : C} (hT : Limits.IsTerminal T)
    (hB : PositiveCohomologyVanishes S.X₁) :
    Function.Surjective (S.g.hom.app (op T)) := by
  letI := hB 1 (by decide)
  exact sections_surjective_of_H1_zero hS hT

end Ueda.Cartan
