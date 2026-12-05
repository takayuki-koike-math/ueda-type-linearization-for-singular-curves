module

public import UedaTypeLinearization.CoverConstruction.FramedCoefficientSheaf

/-! Holomorphic, whole-open injective polynomial coordinates of the
constructed coefficient sheaf. Their frame action is t*(t^-1)^q. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem linearEquiv_apply_one_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : R ≃ₗ[R] M) (a : R) : e a = a • e 1 := by
  simpa only [smul_eq_mul, mul_one] using e.map_smul a 1

namespace TwistedGraded
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {Z : Set X} (D : GradedGerm.Generator (E := E) Z)

theorem coefficient_reconstruction (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) (p : U) :
    D.frame q p.val (hU p.property) ((coefficientEquiv D q U hU s).val p) =
      s.val p (D.frame 1 p.val (hU p.property) 1) := by
  change (D.frame q p.val (hU p.property))
    ((D.frame q p.val (hU p.property)).symm (s.val p ((D.basisSection 1 U hU).val p))) = _
  rw [LinearEquiv.apply_symm_apply, D.frame_one]

def polynomialCoordinates (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Section (E := E) Z q U →+ (X → Fin 1 → MvPolynomial (Fin 1) ℂ) where
  toFun s x := Transverse.homogeneousPolynomial q
    (Conormal.scalarFunction Z U (coefficientEquiv D q U hU s) x)
  map_zero' := by
    funext x i
    change MvPolynomial.monomial (Finsupp.single 0 q)
      (Conormal.scalarFunction Z U (coefficientEquiv D q U hU 0) x) = 0
    rw [(coefficientEquiv D q U hU).map_zero, (Conormal.scalarFunction Z U).map_zero]
    exact map_zero (MvPolynomial.monomial _)
  map_add' a b := by
    funext x i
    change MvPolynomial.monomial (Finsupp.single 0 q)
      (Conormal.scalarFunction Z U (coefficientEquiv D q U hU (a + b)) x) = _
    rw [(coefficientEquiv D q U hU).map_add, (Conormal.scalarFunction Z U).map_add]
    exact map_add (MvPolynomial.monomial _) _ _

theorem polynomialCoordinates_zero_outside (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) (x : X) (hx : x ∉ ambientCenterRegion Z U) :
    polynomialCoordinates D q U hU s x = 0 := by
  funext i
  simp [polynomialCoordinates, Conormal.scalarFunction_zero_outside Z U _ x hx,
    Transverse.homogeneousPolynomial]

theorem polynomialCoordinates_homogeneous (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) (x : X) :
    VectorHomogeneous q (polynomialCoordinates D q U hU s x) := by
  intro i d hd
  by_cases he : Finsupp.single (0 : Fin 1) q = d
  · rw [← he, Finsupp.degree_single]
  · exact False.elim (hd (by simp [polynomialCoordinates, Transverse.homogeneousPolynomial,
      MvPolynomial.coeff_monomial, he]))

theorem polynomialCoordinates_holomorphic (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) (i : Fin 1) (d : Fin 1 →₀ ℕ) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U)
      (fun x => (polynomialCoordinates D q U hU s x i).coeff d) := by
  classical
  by_cases he : Finsupp.single (0 : Fin 1) q = d
  · simpa [polynomialCoordinates, Transverse.homogeneousPolynomial,
      MvPolynomial.coeff_monomial, he] using
      Conormal.scalarFunction_holomorphic Z U (coefficientEquiv D q U hU s)
  · intro x hx
    exact ⟨univ, isOpen_univ, mem_univ x, fun _ => 0, contMDiffOn_const,
      fun y hy => by simp [polynomialCoordinates, Transverse.homogeneousPolynomial,
        MvPolynomial.coeff_monomial, he]⟩

theorem polynomialCoordinates_injective (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s t : Section (E := E) Z q U)
    (h : EqOn (polynomialCoordinates D q U hU s) (polynomialCoordinates D q U hU t)
      (ambientCenterRegion Z U)) : s = t := by
  apply (coefficientEquiv D q U hU).injective
  apply Conormal.scalarFunction_eqOn_injective Z U
  intro x hx
  simpa only [polynomialCoordinates, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    RankOne.scalarCoefficient_monomial] using congrArg (RankOne.scalarCoefficient q) (h hx)

theorem polynomialCoordinates_restrict (q : ℕ) {U V : Opens Z} (hV : V ≤ D.region) (h : U ≤ V)
    (s : Section (E := E) Z q V) :
    EqOn (polynomialCoordinates D q U (h.trans hV) (restriction Z q (homOfLE h) s))
      (polynomialCoordinates D q V hV s) (ambientCenterRegion Z U) := by
  intro x hx
  change Transverse.homogeneousPolynomial q _ = Transverse.homogeneousPolynomial q _
  rw [coefficientEquiv_restrict D q hV h s]
  exact congrArg (Transverse.homogeneousPolynomial q)
    (Conormal.scalarFunction_restrict Z h (coefficientEquiv D q V hV s) hx)

end TwistedGraded

namespace Geometry.FramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)
  (T : Λ → Λ → X → ℂ)
  (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

include hframe

theorem coefficient_ring_weight (q : ℕ) (i j : G.Index) (U : Opens C)
    (hi : U ≤ (G.gradedGenerator i).region) (hj : U ≤ (G.gradedGenerator j).region)
    (s : TwistedGraded.Section (E := ℂ × ℂ) C q U) (x : U) :
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x.val : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x.val : X)} (T (G.source i) (G.source j) x.val))) ^ q *
        (TwistedGraded.coefficientEquiv (G.gradedGenerator i) q U hi s).val x =
    Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x.val : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x.val : X)} (T (G.source i) (G.source j) x.val)) *
        (TwistedGraded.coefficientEquiv (G.gradedGenerator j) q U hj s).val x := by
  let t := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x.val : X))
    (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) {(x.val : X)} (T (G.source i) (G.source j) x.val))
  let ci := (TwistedGraded.coefficientEquiv (G.gradedGenerator i) q U hi s).val x
  let cj := (TwistedGraded.coefficientEquiv (G.gradedGenerator j) q U hj s).val x
  let ei := (G.gradedGenerator i).frame q x.val (hi x.property)
  let ej := (G.gradedGenerator j).frame q x.val (hj x.property)
  apply ej.injective
  change ej (t ^ q * ci) = ej (t * cj)
  calc
    ej (t ^ q * ci) = t ^ q • ej ci := ej.map_smul (t ^ q) ci
    _ = ei ci := by
      rw [linearEquiv_apply_one_smul ei ci, linearEquiv_apply_one_smul ej ci]
      rw [G.graded_basis_transition T hframe i j q x.val (hi x.property) (hj x.property)]
      exact smul_comm _ _ _
    _ = s.val x ((G.gradedGenerator i).frame 1 x.val (hi x.property) 1) :=
      TwistedGraded.coefficient_reconstruction _ q U hi s x
    _ = t • s.val x ((G.gradedGenerator j).frame 1 x.val (hj x.property) 1) := by
      have hb : (G.gradedGenerator i).frame 1 x.val (hi x.property) 1 =
          t • (G.gradedGenerator j).frame 1 x.val (hj x.property) 1 := by
        simpa only [pow_one] using
          G.graded_basis_transition T hframe i j 1 x.val (hi x.property) (hj x.property)
      rw [hb, map_smul]
    _ = t • ej cj := congrArg (fun v => t • v)
      (TwistedGraded.coefficient_reconstruction _ q U hj s x).symm
    _ = ej (t * cj) := (ej.map_smul t cj).symm

variable (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)

theorem coefficient_function_weight (q : ℕ) (i j : G.Index) (U : Opens C)
    (hi : U ≤ (G.gradedGenerator i).region) (hj : U ≤ (G.gradedGenerator j).region)
    (s : TwistedGraded.Section (E := ℂ × ℂ) C q U) (x : X) (hx : x ∈ ambientCenterRegion C U) :
    Conormal.scalarFunction C U (TwistedGraded.coefficientEquiv (G.gradedGenerator i) q U hi s) x =
      RankOne.phase (G.unitaryTransition T hunit i j x) q *
        Conormal.scalarFunction C U (TwistedGraded.coefficientEquiv (G.gradedGenerator j) q U hj s) x := by
  obtain ⟨x, hx, rfl⟩ := hx
  have hnum := congrArg (Conormal.pointValue (E := ℂ × ℂ) C x)
    (G.coefficient_ring_weight T hframe q i j U hi hj s ⟨x, hx⟩)
  simp only [map_mul, map_pow] at hnum
  rw [Conormal.scalarFunction_at C U _ ⟨x, hx⟩, Conormal.scalarFunction_at C U _ ⟨x, hx⟩]
  rw [RankOne.phase, RankOne.unitary_inverse_entry,
    G.unitaryTransition_entry T hunit i j x ⟨hi hx, hj hx⟩]
  have ht : T (G.source i) (G.source j) x ≠ 0 := by
    intro hz
    have hn := G.transition_unit_norm T hunit i j x ⟨hi hx, hj hx⟩
    simp [hz] at hn
  apply mul_left_cancel₀ (pow_ne_zero q ht)
  calc
    _ = T (G.source i) (G.source j) x * _ := hnum
    _ = _ := by
      rw [show T (G.source i) (G.source j) x ^ q *
        (T (G.source i) (G.source j) x * (T (G.source i) (G.source j) x)⁻¹ ^ q *
          Conormal.pointValue C x ((TwistedGraded.coefficientEquiv (G.gradedGenerator j) q U hj s).val ⟨x, hx⟩)) =
        (T (G.source i) (G.source j) x ^ q * (T (G.source i) (G.source j) x)⁻¹ ^ q) *
          (T (G.source i) (G.source j) x *
            Conormal.pointValue C x ((TwistedGraded.coefficientEquiv (G.gradedGenerator j) q U hj s).val ⟨x, hx⟩)) by ring,
        ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

/-- Completed polynomial-frame record for every degree on the same actual
coefficient sheaf, with holomorphic coordinates and whole-open injectivity. -/
def polynomialFrameSheaf (q : ℕ) :
    PolynomialFrameSheaf 𝓘(ℂ, ℂ × ℂ) C G.domain G.isOpen
      (TwistedGraded.sectionSheaf (E := ℂ × ℂ) C q) (G.unitaryTransition T hunit) q where
  coordinates i U hU := TwistedGraded.polynomialCoordinates (G.gradedGenerator i) q U hU
  zero_outside i U hU := TwistedGraded.polynomialCoordinates_zero_outside (G.gradedGenerator i) q U hU
  homogeneous i U hU s x _ := TwistedGraded.polynomialCoordinates_homogeneous (G.gradedGenerator i) q U hU s x
  holomorphic i U hU := TwistedGraded.polynomialCoordinates_holomorphic (G.gradedGenerator i) q U hU
  injective i U hU := TwistedGraded.polynomialCoordinates_injective (G.gradedGenerator i) q U hU
  restrict i U W hU hWU s := TwistedGraded.polynomialCoordinates_restrict (G.gradedGenerator i) q hU hWU s
  frame i j U hi hj s x hx := by
    change Transverse.homogeneousPolynomial q _ =
      fischerPolynomialTransport _ (Transverse.homogeneousPolynomial q _)
    rw [RankOne.transport_monomial, G.coefficient_function_weight T hframe hunit q i j U hi hj s x hx]

end Geometry.FramedMixedCover
end
end Ueda
