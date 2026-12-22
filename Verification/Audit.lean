import UedaSupplement
import Lean

/-! Compare each final theorem directly with its published Round 84 counterpart. -/
open Lean Meta Elab Command
namespace RiemannPublicCheck

def check (old new : Name) (isSecond : Bool) : MetaM Unit := do
  let oldType := (← getConstInfo old).type
  let newType := (← getConstInfo new).type
  let expected ← forallBoundedTelescope oldType (some 5) fun xs body => do
    unless xs.size == 5 do throwError "unexpected prefix in {old}"
    let .forallE _ dom tail _ := body | throwError "missing Cartan record"
    unless dom.isAppOf `Ueda.Geometry.SurfaceCartanCore do throwError "unexpected Cartan record"
    let proof := mkAppN (mkConst `Ueda.Manuscript.surfaceCartanCore_from_anns) (xs.extract 0 4)
    unless ← isDefEq dom (← inferType proof) do throwError "wrong Cartan specialization"
    let rest := tail.instantiate1 proof
    if !isSecond then mkForallFVars xs rest
    else
      forallBoundedTelescope rest (some 9) fun ys conclusion => do
        unless ys.size == 9 do throwError "missing A04 parameter"
        let h := ys[8]!
        unless (← inferType h).isConstOf `Ueda.Background.LojasiewiczCompactCurveTriangulation do
          throwError "unexpected A04 type"
        if conclusion.containsFVar h.fvarId! then throwError "A04 still appears in the conclusion"
        mkForallFVars (xs ++ ys.extract 0 8) conclusion
  unless ← isDefEq expected newType do throwError "public signature mismatch for {new}"
  let axs ← collectAxioms new
  for a in axs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do throwError "unexpected axiom {a}"
  logInfo m!"PASS {old} -> {new} | Round 84 match | axioms {axs}"

run_cmd liftTermElabM do
  check `Ueda.Manuscript.theorem_1_1_normalization_foundations
    `Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns false
  check `Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary
    `Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns false
  check `Ueda.Manuscript.theorem_1_2_normalization_foundations
    `Ueda.Manuscript.theorem_1_2_riemann_from_anns true
  check `Ueda.Manuscript.theorem_1_2_normalization_foundations_arbitrary
    `Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns true


/-- The paper-facing aliases must retain the entire original signature. -/
def checkWrapper (original wrapper : Name) : MetaM Unit := do
  let oldType := (← getConstInfo original).type
  let newType := (← getConstInfo wrapper).type
  unless ← isDefEq oldType newType do
    throwError "wrapper changed the signature: {wrapper}"
  let axs ← collectAxioms wrapper
  for a in axs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected axiom in {wrapper}: {a}"
  logInfo m!"PASS wrapper {wrapper} | exact type | axioms {axs}"

run_cmd liftTermElabM do
  checkWrapper `Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns `UedaSupplement.theorem_1_1
  checkWrapper `Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns `UedaSupplement.theorem_1_1_arbitrary
  checkWrapper `Ueda.Manuscript.theorem_1_2_riemann_from_anns `UedaSupplement.theorem_1_2
  checkWrapper `Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns `UedaSupplement.theorem_1_2_arbitrary

end RiemannPublicCheck
