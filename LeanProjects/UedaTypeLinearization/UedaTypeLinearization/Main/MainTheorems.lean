module

public import UedaTypeLinearization.Main.ProperPowerMap
public import UedaTypeLinearization.Main.LocalRoots
public import UedaTypeLinearization.Main.RootAtlasBridge
public import UedaTypeLinearization.Main.GeneratorComparison

/-!
# Explicit relative endpoints towards Theorems 1.1 and 1.2

Source status: NOT compiled in this session.

These are conditional prepared-cover statements. They are not advertised
as formalizations of the printed theorems under only the printed geometric
hypotheses. In particular, they do not construct `PreparedCover` from a
compact reduced curve, identify its finite-order condition with a formal
line bundle, derive the geometric uniform Cech estimates, or prove the
proper-surjective-map equivalence with prescribed flat frames. Round 3
adds the reverse finite root-atlas construction at the actual point-ideal
level, but does not identify its frames with the separately prescribed ones.
Round 4 constructs finite common-refinement unit comparisons, their actual
centre-quotient transition relation, and a first-order normalization
criterion. Local constancy of the comparison and the full prescribed-frame
normalization are still not proved.

Every additional input occurs in the type. No global axiom or unfinished
proof term is used. See HANDOFF_BACK.md and MATHEMATICAL_SCOPE.md for the
exact gap between these endpoints and the manuscript.
-/

open scoped Topology Manifold ContDiff
open Set

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]

/-- The (i) <-> (ii) part of Theorem 1.1 in the inherited prepared-cover
model. The positive order and center roots are explicit; no claim is made
here that the order is minimal or that finite monodromy supplies the cost
bound. Roots on ambient overlaps are obtained by a further shrinking. -/
public theorem theorem11_i_iff_ii_relative
    (P : PreparedCover E X J (Fin 1)) (hbasis : P.AdmissibleBasis)
    (m : ℕ) (_hm : 0 < m)
    (hroots : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (P.T j k p 0 0) ^ m = 1)
    (A : ℝ) (hA : 0 < A) (hcost : ∀ n, 2 * P.K n * P.D n ≤ A) :
    P.InfiniteType ↔ ∃ L : LinearizedSystem P, L.RootTransitions m := by
  constructor
  · intro hinfinite
    obtain ⟨L⟩ := P.linearize_of_bounded_cost hinfinite A hA hcost
    obtain ⟨L', hL'⟩ := L.ensure_transition_property
      (fun _ _ T => T 0 0 ^ m = 1) hroots
    exact ⟨L', hL'⟩
  · rintro ⟨L, _hroot⟩
    exact L.infiniteType hbasis

/-- Version with a finite family of degreewise cost bounds. For a torsion
bundle, relating its tensor powers to these scalar models is still to be
formalized. This theorem only carries out the finite-bound argument. -/
public theorem theorem11_i_iff_ii_of_finite_models_relative
    (P : PreparedCover E X J (Fin 1)) (hbasis : P.AdmissibleBasis)
    (m : ℕ) (hm : 0 < m)
    (hroots : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (P.T j k p 0 0) ^ m = 1)
    {A : Type*} [Fintype A] (cost : A → ℝ) (index : ℕ → A)
    (hcost : ∀ n, 2 * P.K n * P.D n ≤ cost (index n)) :
    P.InfiniteType ↔ ∃ L : LinearizedSystem P, L.RootTransitions m := by
  obtain ⟨B, hB, hbound⟩ := finite_family_positive_bound cost
  exact theorem11_i_iff_ii_relative P hbasis m hm hroots B hB
    (fun n => (hcost n).trans (hbound (index n)))

/-- Forward portion of (i) -> (iii) that has been implemented: a global
holomorphic function on the realized neighborhood, locally u_j^m and with
zero fiber the center. Its point ideal multiplicity is given by
`PowerFunction.principalIdeal_eq_center_pow`. There is deliberately NO
claim of properness or surjectivity onto the unit disc in this endpoint. -/
public theorem theorem11_power_function_relative
    (P : PreparedCover E X J (Fin 1)) (hinfinite : P.InfiniteType)
    (m : ℕ) (hm : 0 < m)
    (hroots : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (P.T j k p 0 0) ^ m = 1)
    (A : ℝ) (hA : 0 < A) (hcost : ∀ n, 2 * P.K n * P.D n ≤ A) :
    ∃ L : LinearizedSystem P, L.RootTransitions m ∧ Nonempty (PowerFunction L m) := by
  obtain ⟨L⟩ := P.linearize_of_bounded_cost hinfinite A hA hcost
  obtain ⟨L', hL'⟩ := L.ensure_transition_property
    (fun _ _ T => T 0 0 ^ m = 1) hroots
  exact ⟨L', hL', L'.exists_powerFunction m hm hL'⟩

/-- Forward proper-map endpoint for the prepared rank-one model.

Local compactness, nonemptiness, and empty interior of the centre are
explicit, because the inherited general model does not encode that its
centre is an actual hypersurface in a finite-dimensional manifold.
Properness and surjectivity themselves are proved, not input fields.

For the returned `G`, `G.toMap` is a proper surjection to the unit disc,
`G.toFun` is holomorphic on its open source, and
`G.principalIdeal_eq_center_pow` gives the exact point-ideal multiplicity.
The reverse implication and the construction of `P` remain separate. -/
public theorem theorem11_proper_map_relative
    [LocallyCompactSpace X]
    (P : PreparedCover E X J (Fin 1)) (hinfinite : P.InfiniteType)
    (hne : P.Z.Nonempty) (hthin : interior P.Z = ∅)
    (m : ℕ) (hm : 0 < m)
    (hroots : ∀ j k (p : StalkOverlapPoints P.Z P.V j k),
      (P.T j k p 0 0) ^ m = 1)
    (A : ℝ) (hA : 0 < A) (hcost : ∀ n, 2 * P.K n * P.D n ≤ A) :
    ∃ L : LinearizedSystem P, L.RootTransitions m ∧ Nonempty (ProperPowerMap L m) := by
  obtain ⟨L, hL, hF⟩ := theorem11_power_function_relative P hinfinite m hm hroots A hA hcost
  obtain ⟨F⟩ := hF
  exact ⟨L, hL, F.exists_properPowerMap hne hthin⟩


/-- The reverse root-atlas step for an arbitrary holomorphic function in
an already prepared rank-one model. This does NOT assume infinite type,
linearization, properness, a local unit factorization, or transition data.
All local roots and full-overlap transitions are constructed from hdiv.
The output is not yet normalized to P's prescribed first-order frames. -/
public theorem theorem11_root_atlas_relative
    (P : PreparedCover E X J (Fin 1))
    (Ω : Set X) (hΩ : IsOpen Ω) (hZΩ : P.Z ⊆ Ω)
    (hthin : interior P.Z = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (m : ℕ) (hm : 0 < m)
    (hdiv : ∀ p (hp : p ∈ P.Z),
      Ideal.span {scalarPointGerm Ω hΩ f hf p (hZΩ hp)} =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m) :
    ∃ t : Finset P.Z, Nonempty (RootAtlas E X (↥t) P.Z Ω f m) := by
  exact P.exists_finite_rootAtlas_of_pointIdeals Ω hΩ hZΩ hthin f hf m hm hdiv

/-- Extend the root-atlas endpoint with a finite common refinement and
actual nonvanishing holomorphic comparison coefficients relative to the
initial scalar generators. No coefficient/flat-comparison hypothesis is
added. The quotient compatibility and first-order criterion are proved in
GeneratorComparison; their local constancy still remains to be shown. -/
public theorem theorem11_compared_root_atlas_relative
    (P : PreparedCover E X J (Fin 1))
    (Ω : Set X) (hΩ : IsOpen Ω) (hZΩ : P.Z ⊆ Ω)
    (hthin : interior P.Z = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (m : ℕ) (hm : 0 < m)
    (hdiv : ∀ p (hp : p ∈ P.Z),
      Ideal.span {scalarPointGerm Ω hΩ f hf p (hZΩ hp)} =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m) :
    ∃ t : Finset P.Z, ∃ B : RootAtlas E X (↥t) P.Z Ω f m,
      ∃ q : Finset P.Z,
        Nonempty (CommonUnitRefinement P.scalarDefiningCover B.toScalarDefiningCover (↥q)) := by
  obtain ⟨t, ⟨B⟩⟩ := theorem11_root_atlas_relative P Ω hΩ hZΩ hthin f hf m hm hdiv
  obtain ⟨q, hq⟩ := P.scalarDefiningCover.exists_finite_commonUnitRefinement
    B.toScalarDefiningCover P.hZ
  exact ⟨t, B, q, hq⟩

/-- Theorem 1.2 in the explicit prepared rank-one model. The Diophantine
sequence and its difference inequality are derived, not assumed. The
normalization estimate K_n <= K0/d and bounded extension constants remain
explicit geometric inputs. No locally irreducible curve or Picard-group
identification is manufactured by this theorem. -/
public theorem theorem12_relative
    (P : PreparedCover E X J (Fin 1)) (hbasis : P.AdmissibleBasis)
    {G : Type*} [CommGroup G] [MetricSpace G] (g : G)
    (hinvariant : ∀ a b c : G, dist (a * c) (b * c) = dist a b)
    (c alpha K0 D0 : ℝ) (hc : 0 < c) (halpha : 0 < alpha)
    (hK0 : 0 < K0) (hD0 : 0 < D0)
    (hlower : ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ powerDistance g n)
    (hKbound : ∀ n, P.K n ≤ K0 / powerDistance g (n + 1))
    (hDbound : ∀ n, P.D n ≤ D0) :
    P.InfiniteType ↔ Nonempty (LinearizedSystem P) := by
  exact P.infiniteType_iff_linearized hbasis
    (SmallDivisorControl.ofDiophantine P.K P.D P.hK P.hD g hinvariant
      c alpha K0 D0 hc halpha hK0 hD0 hlower hKbound hDbound)

end

end Ueda.Main
