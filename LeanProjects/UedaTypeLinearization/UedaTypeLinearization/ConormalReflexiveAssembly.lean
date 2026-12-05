module

public import UedaTypeLinearization.CoverConstruction.ConormalBiduality

/-! Local freeness, intrinsic normal duality and conormal reflexivity without flatness. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

namespace Conormal
variable (C : Set X)

/-- Natural rank-one local freeness over the actual reduced structure sheaf. -/
def OrdinaryLocallyRankOne (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)) : Prop :=
  ∃ (R : Type) (W : R → Opens C), (∀ p : C, ∃ r, p ∈ W r) ∧
    Nonempty (Formal.LocalBasisData (scalarRingPresheaf (E := ℂ × ℂ) C) M.val W)

end Conormal

namespace Geometry
variable (C : Set X) (hC : ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

include hC hCartier hReduced in
theorem classical_conormal_locally_free :
    Conormal.OrdinaryLocallyRankOne C (Conormal.moduleSheaf (E := ℂ × ℂ) C) :=
  ⟨C, Conormal.equationCover (classicalEquationFamily C hC hCartier),
    Conormal.equationCover_covers _, ⟨classicalConormalBasis C hC hCartier hReduced⟩⟩

include hC hCartier hReduced in
theorem classical_normal_locally_free :
    Conormal.OrdinaryLocallyRankOne C (Conormal.normalModuleSheaf (E := ℂ × ℂ) C) :=
  ⟨C, Conormal.equationCover (classicalEquationFamily C hC hCartier),
    Conormal.equationCover_covers _,
    ⟨(classicalConormalBasis C hC hCartier hReduced).normalBasis
      (fun p => (classicalEquationFamily C hC hCartier p).toPrincipal)⟩⟩

include hC hCartier hReduced in
theorem classical_conormal_reflexive (U : Opens C) :
    Function.Bijective (Conormal.conormalToFunctional (E := ℂ × ℂ) (C := C) (U := U)) :=
  (classicalConormalBasis C hC hCartier hReduced).conormalToFunctional_bijective
    (fun p => (classicalEquationFamily C hC hCartier p).toPrincipal)
    (Conormal.equationCover_covers _) U

def classicalBidualEquiv (U : Opens C) :
    Conormal.Section (E := ℂ × ℂ) C U ≃ Conormal.LocalNormalFunctional (E := ℂ × ℂ) C U :=
  Equiv.ofBijective _ (classical_conormal_reflexive C hC hCartier hReduced U)

theorem classicalBidualEquiv_restrict {U V : Opens C} (i : U ⟶ V)
    (F : Conormal.LocalNormalFunctional (E := ℂ × ℂ) C V) :
    Conormal.sectionRestriction C i ((classicalBidualEquiv C hC hCartier hReduced V).symm F) =
      (classicalBidualEquiv C hC hCartier hReduced U).symm (F.restrict i) := by
  apply (classical_conormal_reflexive C hC hCartier hReduced U).injective
  exact (Conormal.conormalToFunctional_restrict _ i).trans
    ((congrArg (fun H => H.restrict i)
      ((classicalBidualEquiv C hC hCartier hReduced V).apply_symm_apply F)).trans
        ((classicalBidualEquiv C hC hCartier hReduced U).apply_symm_apply (F.restrict i)).symm)

end Geometry
end
end Ueda
