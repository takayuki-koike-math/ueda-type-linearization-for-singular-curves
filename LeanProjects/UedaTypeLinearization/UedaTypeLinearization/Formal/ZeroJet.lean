module

public import UedaTypeLinearization.FormalGeometricAssembly

/-! Numerical functions of the reduced zero jet. Values on a whole
relative open set determine a zero-jet section, while evaluation at a
single point is not asserted injective. Higher jets are not reduced to
their numerical values. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def pointReduction (C : Set X) (n : ℕ) (p : C) :
    PointRing (E := E) C n p →+* Conormal.PointRing (E := E) C p :=
  Ideal.Quotient.factor (Ideal.pow_le_self (by omega : n + 1 ≠ 0))

def pointValue (C : Set X) (n : ℕ) (p : C) : PointRing (E := E) C n p →+* ℂ :=
  (Conormal.pointValue C p).comp (pointReduction C n p)

theorem pointValue_mk (C : Set X) (n : ℕ) (p : C)
    (f : HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X)) :
    pointValue C n p (Ideal.Quotient.mk _ f) =
      holomorphicValue 𝓘(ℂ, E) (p : X) (by simp) f := rfl

theorem pointValue_truncate (C : Set X) {m n : ℕ} (h : m ≤ n) (p : C)
    (a : PointRing (E := E) C n p) :
    pointValue C m p (pointTruncate C h p a) = pointValue C n p a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

def sectionFunction (C : Set X) (n : ℕ) (U : Opens C) : Section (E := E) C n U →+ (X → ℂ) where
  toFun s x := if hx : x ∈ C then
    if hu : (⟨x, hx⟩ : C) ∈ U then pointValue C n ⟨x, hx⟩ (s.val ⟨⟨x, hx⟩, hu⟩) else 0
    else 0
  map_zero' := by funext x; dsimp; split_ifs <;> simp
  map_add' a b := by funext x; dsimp; split_ifs <;> simp

@[simp] theorem sectionFunction_at (C : Set X) (n : ℕ) (U : Opens C)
    (s : Section (E := E) C n U) (p : U) :
    sectionFunction C n U s p.val = pointValue C n p.val (s.val p) := by
  simp only [sectionFunction, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    dite_eq_left p.val.property, dite_eq_left p.property]

theorem NearRepresentative.function_eq {C : Set X} {n : ℕ} {U : Opens C}
    {s : Section (E := E) C n U} {p : U} (A : NearRepresentative s p)
    (x : X) (hx : x ∈ C ∩ A.domain) :
    sectionFunction C n U s x = A.func x := by
  have he := congrArg (pointValue (E := E) C n ⟨x, hx.1⟩) (A.represents x hx)
  rw [← sectionFunction_at C n U s ⟨⟨x, hx.1⟩, A.trace_subset x hx⟩] at he
  exact he.symm.trans (by rfl)

theorem sectionFunction_holomorphic (C : Set X) (n : ℕ) (U : Opens C)
    (s : Section (E := E) C n U) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion C U)
      (sectionFunction C n U s) := by
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨A⟩ := s.exists_nearRepresentative ⟨p, hp⟩
  refine ⟨A.domain, A.isOpen, A.point_mem, A.func, A.holomorphic, ?_⟩
  rintro y ⟨⟨r, hr, rfl⟩, hy⟩
  exact (A.function_eq r ⟨r.property, hy⟩).symm

theorem zeroJet_function_injective (C : Set X) (U : Opens C) :
    Function.Injective (sectionFunction (E := E) C 0 U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply Subtype.ext
  funext p
  obtain ⟨A⟩ := s.exists_nearRepresentative p
  have hz : ∀ x ∈ C ∩ A.domain, A.func x = 0 := by
    intro x hx
    rw [← A.function_eq x hx]
    exact congrFun hs x
  rw [← A.represents p.val ⟨p.val.property, A.point_mem⟩]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [Nat.zero_add, pow_one] using
    scalarPointGerm_mem_center_of_vanishing C A.domain A.isOpen A.func A.holomorphic hz
      p.val ⟨p.val.property, A.point_mem⟩

theorem zeroJet_eq_of_values (C : Set X) (U : Opens C)
    (s t : Section (E := E) C 0 U)
    (h : ∀ p : U, pointValue C 0 p.val (s.val p) = pointValue C 0 p.val (t.val p)) : s = t := by
  apply zeroJet_function_injective C U
  funext x
  dsimp only [sectionFunction, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with hx hu
  · exact h ⟨⟨x, hx⟩, hu⟩
  all_goals rfl

def unitPointValue {C : Set X} {U : Opens C} (u : (Completion (E := E) C U)ˣ) (p : U) : ℂ :=
  pointValue C 0 p.val (unitJetAt u 0 p)

theorem unitPointValue_ne_zero {C : Set X} {U : Opens C}
    (u : (Completion (E := E) C U)ˣ) (p : U) : unitPointValue u p ≠ 0 := by
  exact (u.isUnit.map ((pointValue C 0 p.val).comp
    ((evaluation C 0 U p).comp (project C U 0)))).ne_zero

theorem unitPointValue_at_order {C : Set X} {U : Opens C}
    (u : (Completion (E := E) C U)ˣ) (n : ℕ) (p : U) :
    pointValue C n p.val (unitJetAt u n p) = unitPointValue u p := by
  rw [← pointValue_truncate C (Nat.zero_le n) p.val]
  exact congrArg (fun s : Section (E := E) C 0 U => pointValue C 0 p.val (s.val p))
    (project_compatible C U u.val (Nat.zero_le n))

end
end Ueda.Formal
