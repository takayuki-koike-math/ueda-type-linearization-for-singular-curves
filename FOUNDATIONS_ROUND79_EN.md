# Round79: preparation and analytic factoriality

The original C02 proposition `PlaneWeierstrassPreparation` is derived from C04,
without altering its output structure. The theorem includes invertible linear
coordinates, polydisc radii inside the prescribed neighborhood, a nonvanishing
analytic unit, and monic analytic coefficient functions with the prescribed
central vanishing.

The proof follows the contraction-based route of ANNS III.1.27–33, printed
pp.377–384. The implementation uses the sup-norm Banach algebra of actual bounded
holomorphic functions, rather than literally reproducing the
Hilbert-norm argument in ANNS. Its Taylor-tail operator is iterated dslope; Schwarz
estimates give norm at most (2/r)^n. Central normalization and shrinking construct
the strict contraction bound. Mathlib's proved Banach fixed-point theorem yields
the quotient, then the polynomial remainder and analytic unit are recovered.

The same contraction proves division uniqueness. The polynomial-to-analytic-germ
map is proved injective and reflects divisibility by distinguished polynomials.
The proved coefficient-germ DVR and polynomial UFD then give prime irreducible
analytic germs. Noetherianity supplies well-founded factorization. Actual surface
stalks receive UFD via their existing analytic coordinate ring equivalence.

Main modules, under `UedaTypeLinearization/Preparation/`:

1. `FixedPointDivision`, `BoundedHolomorphic`, `ParametricSlope`, `SlopeAlgebra`,
   `BoundedTaylorDivision`: the actual Banach algebra and bounded tail operator.
2. `NormalizedDivision`, `CompactShrinking`, `RegularDirection`, `GermPreparation`,
   `PlanePreparationDerived`: the full original C02.
3. `PolynomialSlopes`, `ContractingDomain`, `DivisionUniqueness`,
   `PolynomialRepresentatives`, `DistinguishedDivisibility`, `DistinguishedDivision`,
   `DistinguishedPrime`, `PreparedAssociation`, `AnalyticPlaneFactorial`: actual germ UFD.
4. `SurfaceFactorial`, `ReducedAnalyticFoundations`: surface stalks, local equations,
   and the reduced local premise record.

The decisive theorem types are:

```lean
Ueda.Background.PlaneHolomorphicAnalytic → Ueda.Background.PlaneWeierstrassPreparation
Ueda.Background.PlaneHolomorphicAnalytic → UniqueFactorizationMonoid Ueda.Extension.AnalyticPlaneGerm
```

The five remaining named families are unchanged: holomorphic analyticity C04;
finite normalization and one-dimensional consequences C12; Oka II A02; Cartan B
for Stein domains in C² A03; compact analytic curve triangulation A04.
Theorem 1.1 requires the first four, while the combined profile also includes A04
for Theorem 1.2. There is no new independent Ueda estimate.

The general all-regular-local-rings assertion A01 is not proved here; it is no
longer needed by the manuscript endpoints. The result concerns actual convergent
analytic germs, not a substituted formal power-series ring. No new comparison
with a separate analytic topology on the whole Picard group is claimed.
