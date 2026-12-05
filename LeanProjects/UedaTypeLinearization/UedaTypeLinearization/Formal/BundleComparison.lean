module

public import UedaTypeLinearization.Formal.CartierTransitions

/-! Trivializations of the actual formal Cartier/normal comparison
cocycle. Cancellation is performed one jet order higher, before
truncation. No finite-order coherence or same-order cancellation is
assumed. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem unit_comparison_iff {A : Type*} [CommRing A] (g t : Aˣ) (a b : A) :
    a * (g : A) = (t : A) * b ↔ a = (↑(t * g⁻¹) : A) * b := by
  constructor
  · intro h
    have hh := congrArg (fun z : A => z * (↑(g⁻¹) : A)) h
    simpa only [mul_assoc, Units.mul_inv g, mul_one, Units.val_mul,
      mul_left_comm b (↑(g⁻¹) : A), mul_comm b (↑(g⁻¹) : A)] using hh
  · intro h
    rw [h]
    change ((t : A) * (↑(g⁻¹) : A) * b) * (g : A) = (t : A) * b
    calc
      _ = (t : A) * b * ((↑(g⁻¹) : A) * (g : A)) := by ring
      _ = _ := by rw [Units.inv_mul g, mul_one]

theorem unitJetAt_truncate {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    {C : Set X} {U : Opens C} (u : (Completion (E := E) C U)ˣ)
    {m n : ℕ} (h : m ≤ n) (p : U) :
    pointTruncate C h p.val (unitJetAt u n p) = unitJetAt u m p :=
  congrArg (fun s : Section (E := E) C m U => s.val p)
    (project_compatible C U u.val h)

variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def BundleEquations (hthin : interior P.Z = ∅)
    (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
      (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ) : Prop :=
  ∀ (n : ℕ) (r s : R) (p : StalkOverlapPoints P.Z domain r s),
    let q := refinedStalkPoint P.Z P.V domain source subordinate r s p
    unitJetAt (coefficient r) n ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩ =
      unitJetAt (comparisonTransition P hthin (source r) (source s)) n
        ⟨⟨p.val, p.property.1⟩, q.property.2⟩ *
      unitJetAt (coefficient s) n ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩

/-- A Čech trivialization of [C] tensor N^-1 over the genuine formal
completion sheaf, after an ambient-open refinement covering C. -/
structure BundleTrivialization (hthin : interior P.Z = ∅) (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
    (Conormal.centerOpen P.Z (domain r) (isOpen r)))ˣ
  equation : BundleEquations P hthin domain isOpen source subordinate coefficient

def HasFormalCartierTrivialization (hthin : interior P.Z = ∅) : Prop :=
  ∃ R : Type, Nonempty (BundleTrivialization P hthin R)

theorem bundleEquations_of_transitionEquations (hthin : interior P.Z = ∅)
    (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
      (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ)
    (H : TransitionEquations P domain hW source subordinate coefficient) :
    BundleEquations P hthin domain hW source subordinate coefficient := by
  intro n r s p
  let q := refinedStalkPoint P.Z P.V domain source subordinate r s p
  let pr : Conormal.centerOpen P.Z (domain r) (hW r) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩
  let ps : Conormal.centerOpen P.Z (domain s) (hW s) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩
  let I := centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X)
  let sg := P.initialScalarGerm (source r) p q.property.2.1
  let tg := P.initialScalarGerm (source s) p q.property.2.2
  let g : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ := generatorRatio P (source r) (source s) q
  let t : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ := flatUnit P (source r) (source s) q
  let mk := Ideal.Quotient.mk (I ^ (n + 2))
  let ar := unitJetAt (coefficient r) (n + 1) pr
  let as' := unitJetAt (coefficient s) (n + 1) ps
  have he : ar * mk sg = mk t.val * (as' * mk tg) := H (n + 1) r s p
  have hg : sg = g.val * tg := generatorRatio_spec P (source r) (source s) q
  have he' : (ar * mk g.val) * mk tg = (mk t.val * as') * mk tg := by
    calc
      _ = ar * mk sg := by rw [hg, map_mul, mul_assoc]
      _ = _ := he
      _ = _ := (mul_assoc _ _ _).symm
  have hgen : Ideal.span {tg} = I :=
    P.scalarDefiningCover.generates (source s) p ⟨p.property.1, q.property.2.2⟩
  have hcancel := quotient_cancel_generator I tg hgen
    (initialScalar_cancel P hthin (source s) p q.property.2.2) n
    (ar * mk g.val) (mk t.val * as') he'
  rw [map_mul, map_mul] at hcancel
  change pointTruncate P.Z (by omega : n ≤ n + 1) pr.val ar *
      Ideal.Quotient.mk (I ^ (n + 1)) g.val =
    Ideal.Quotient.mk (I ^ (n + 1)) t.val *
      pointTruncate P.Z (by omega : n ≤ n + 1) ps.val as' at hcancel
  rw [unitJetAt_truncate, unitJetAt_truncate] at hcancel
  let mk0 := Ideal.Quotient.mk (I ^ (n + 1))
  have hb := (unit_comparison_iff (Units.map mk0.toMonoidHom g)
    (Units.map mk0.toMonoidHom t) (unitJetAt (coefficient r) n pr)
      (unitJetAt (coefficient s) n ps)).mp hcancel
  change unitJetAt (coefficient r) n pr =
    unitJetAt (comparisonTransition P hthin (source r) (source s)) n
      ⟨⟨p.val, p.property.1⟩, q.property.2⟩ * unitJetAt (coefficient s) n ps
  rw [comparisonTransition_jet]
  exact hb.trans (by
    change (mk0 t.val * mk0 g.inv) * _ = mk0 (t.val * g.inv) * _
    rw [map_mul])

theorem transitionEquations_of_bundleEquations (hthin : interior P.Z = ∅)
    (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (coefficient : ∀ r, (Completion (E := ℂ × ℂ) P.Z
      (Conormal.centerOpen P.Z (domain r) (hW r)))ˣ)
    (H : BundleEquations P hthin domain hW source subordinate coefficient) :
    TransitionEquations P domain hW source subordinate coefficient := by
  intro n r s p
  let q := refinedStalkPoint P.Z P.V domain source subordinate r s p
  let pr : Conormal.centerOpen P.Z (domain r) (hW r) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.1⟩
  let ps : Conormal.centerOpen P.Z (domain s) (hW s) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2.2⟩
  let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
  let g : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ := generatorRatio P (source r) (source s) q
  let t : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ := flatUnit P (source r) (source s) q
  have hb := H n r s p
  dsimp only at hb
  rw [comparisonTransition_jet] at hb
  have hu : unitJetAt (coefficient r) n pr =
      (↑(Units.map mk.toMonoidHom t * (Units.map mk.toMonoidHom g)⁻¹) : _) *
        unitJetAt (coefficient s) n ps := by
    exact hb.trans (by
      change mk (t.val * g.inv) * _ = (mk t.val * mk g.inv) * _
      rw [map_mul])
  have he := (unit_comparison_iff (Units.map mk.toMonoidHom g)
    (Units.map mk.toMonoidHom t) (unitJetAt (coefficient r) n pr)
      (unitJetAt (coefficient s) n ps)).mpr hu
  change unitJetAt (coefficient r) n pr * mk (P.initialScalarGerm (source r) p q.property.2.1) =
    mk t.val * (unitJetAt (coefficient s) n ps * mk (P.initialScalarGerm (source s) p q.property.2.2))
  have hg : P.initialScalarGerm (source r) p q.property.2.1 =
      g.val * P.initialScalarGerm (source s) p q.property.2.2 :=
    generatorRatio_spec P (source r) (source s) q
  rw [hg, map_mul, ← mul_assoc]
  exact (congrArg (fun z => z * mk (P.initialScalarGerm (source s) p q.property.2.2)) he).trans
    (mul_assoc _ _ _)

def UnnormalizedSystem.toBundleTrivialization {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
    (H : UnnormalizedSystem P R) (hthin : interior P.Z = ∅) : BundleTrivialization P hthin R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers
  coefficient := H.coefficient
  equation := bundleEquations_of_transitionEquations P hthin _ _ _ _ _ H.equation

def BundleTrivialization.toUnnormalized {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
    {hthin : interior P.Z = ∅} (H : BundleTrivialization P hthin R) : UnnormalizedSystem P R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers
  coefficient := H.coefficient
  equation := transitionEquations_of_bundleEquations P hthin _ _ _ _ _ H.equation

theorem cartierTrivialization_iff_unnormalized (hthin : interior P.Z = ∅) :
    HasFormalCartierTrivialization P hthin ↔ HasUnnormalizedComparison P := by
  constructor
  · rintro ⟨R, ⟨H⟩⟩
    exact ⟨R, ⟨H.toUnnormalized⟩⟩
  · rintro ⟨R, ⟨H⟩⟩
    exact ⟨R, ⟨H.toBundleTrivialization hthin⟩⟩

theorem cartierTrivialization_iff_linearized (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalCartierTrivialization P hthin ↔ Nonempty (Main.LinearizedSystem P) :=
  (cartierTrivialization_iff_unnormalized P hthin).trans
    (unnormalized_iff_linearized P hthin hmax hC hadmissible control)

theorem cartierTrivialization_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalCartierTrivialization P hthin ↔ P.InfiniteType :=
  (cartierTrivialization_iff_unnormalized P hthin).trans
    (unnormalized_iff_infiniteType P hthin hmax hC hadmissible control)

end
end Ueda.Formal
