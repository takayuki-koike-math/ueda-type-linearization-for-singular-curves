import UedaTypeLinearization.ManuscriptPreparationFoundationsAssembly
import UedaTypeLinearization.Preparation.AnalyticPlaneFactorial
import UedaTypeLinearization.Preparation.BoundedHolomorphic
import UedaTypeLinearization.Preparation.BoundedTaylorDivision
import UedaTypeLinearization.Preparation.CompactShrinking
import UedaTypeLinearization.Preparation.ContractingDomain
import UedaTypeLinearization.Preparation.DistinguishedDivisibility
import UedaTypeLinearization.Preparation.DistinguishedDivision
import UedaTypeLinearization.Preparation.DistinguishedPrime
import UedaTypeLinearization.Preparation.DivisionUniqueness
import UedaTypeLinearization.Preparation.FixedPointDivision
import UedaTypeLinearization.Preparation.GermPreparation
import UedaTypeLinearization.Preparation.NormalizedDivision
import UedaTypeLinearization.Preparation.ParametricSlope
import UedaTypeLinearization.Preparation.PlanePreparationDerived
import UedaTypeLinearization.Preparation.PolynomialRepresentatives
import UedaTypeLinearization.Preparation.PolynomialSlopes
import UedaTypeLinearization.Preparation.PreparedAssociation
import UedaTypeLinearization.Preparation.ReducedAnalyticFoundations
import UedaTypeLinearization.Preparation.RegularDirection
import UedaTypeLinearization.Preparation.SlopeAlgebra
import UedaTypeLinearization.Preparation.SurfaceFactorial
import Lean
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`Ueda.Preparation.exists_unique_affine_fixedPoint,
      `Ueda.Preparation.boundedHolomorphicComplete,
      `Ueda.Preparation.exists_normalized_division,
      `Ueda.Preparation.normalized_preparation_germ,
      `Ueda.Preparation.exists_regular_direction,
      `Ueda.Preparation.exists_germPreparation,
      `Ueda.Background.planeWeierstrassPreparation_proved,
      `Ueda.Preparation.germ_division_unique,
      `Ueda.Extension.AnalyticPlaneGerm.polynomial_injective,
      `Ueda.Extension.AnalyticPlaneGerm.distinguished_dvd_iff,
      `Ueda.Extension.AnalyticPlaneGerm.distinguished_division,
      `Ueda.Extension.AnalyticPlaneGerm.distinguished_image_prime,
      `Ueda.Extension.AnalyticPlaneGerm.exists_prepared_associate,
      `Ueda.Extension.AnalyticPlaneGerm.analyticPlane_uniqueFactorization,
      `Ueda.surfacePoint_uniqueFactorization] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing construction: {name}"
    let mut ty := ci.type
    while let .forallE _ dom body _ := ty do
      for n in dom.getUsedConstants do
        if ((`Ueda.Background).isPrefixOf n || (`Ueda.Literature).isPrefixOf n) &&
            n != `Ueda.Background.PlaneHolomorphicAnalytic then
          throwError "Unexpected construction premise: {name}, {n}"
      ty := body
    for ax in (← collectAxioms name) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected construction axiom: {name}, {ax}"
    logInfo m!"C02 UFD CONSTRUCTION BOUNDARY {name}: {ci.type}"
  for name in #[`Ueda.Extension.analyticPlaneSubring,
      `Ueda.Extension.analyticCoefficientSubring,
      `Ueda.Preparation.analyticAlgebra,
      `Ueda.Preparation.GermPreparation,
      `Ueda.Extension.PlanePreparation] do
    let some ci := env.find? name | throwError "Missing actual analytic carrier: {name}"
    logInfo m!"ACTUAL ANALYTIC CARRIER {name}: {ci.type}"
    if let .defnInfo d := ci then logInfo m!"DEFINITION {name}: {d.value}"
  logInfo "C02 UFD CONSTRUCTION AUDIT PASSED: Banach contraction; bounded actual holomorphic functions; actual convergent germs; polynomial division reflected; surface-stalk UFD; no general regular-local UFD premise."
