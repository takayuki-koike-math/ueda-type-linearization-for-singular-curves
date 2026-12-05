module

public import UedaTypeLinearization.PrincipalCoefficientBridge

/-! Numerical functions of ACTUAL reduced scalar sections. Evaluation at
one point is not injective. Evaluation on a whole open set is injective,
proved from local holomorphic representatives and the vanishing ideal. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def pointValue (Z : Set X) (p : Z) : PointRing (E := E) Z p →+* ℂ :=
  Ideal.Quotient.lift _ (holomorphicValue 𝓘(ℂ, E) (p : X) (by simp))
    (fun f hf => (mem_holomorphicVanishingIdeal 𝓘(ℂ, E) f).mp
      (centerStalkIdeal_le_maximal 𝓘(ℂ, E) Z p p.property hf) p (by simp))

theorem pointValue_representative {Z : Set X} {U : Opens Z}
    (A : ScalarRepresentative (E := E) Z U) (p : U) :
    pointValue Z p.val (A.value p) = A.func p.val := by
  change holomorphicValue 𝓘(ℂ, E) (p.val : X) (by simp)
    (Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p)) = _
  exact holomorphicValue_representative _ _ A.func rfl _ (by simp)

structure ScalarNearRepresentative {Z : Set X} {U : Opens Z}
    (s : ScalarSection (E := E) Z U) (p : U) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : (p.val : X) ∈ domain
  trace_subset : ∀ x (hx : x ∈ Z ∩ domain), (⟨x, hx.1⟩ : Z) ∈ U
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  represents : ∀ x (hx : x ∈ Z ∩ domain),
    Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z x)
      (Main.scalarPointGerm domain isOpen func holomorphic x hx.2) =
        s.val ⟨⟨x, hx.1⟩, trace_subset x hx⟩

theorem ScalarSection.exists_nearRepresentative {Z : Set X} {U : Opens Z}
    (s : ScalarSection (E := E) Z U) (p : U) : Nonempty (ScalarNearRepresentative s p) := by
  obtain ⟨T, hpT, i, A, hA⟩ := s.property p
  obtain ⟨W, hW, hTW⟩ := isOpen_induced_iff.mp T.isOpen
  have hpW : (p.val : X) ∈ W := by
    change p.val ∈ Subtype.val ⁻¹' W
    rw [hTW]
    exact hpT
  have htrace : ∀ x (hx : x ∈ Z ∩ (W ∩ A.domain)), (⟨x, hx.1⟩ : Z) ∈ T := by
    intro x hx
    change (⟨x, hx.1⟩ : Z) ∈ (T : Set Z)
    rw [← hTW]
    exact hx.2.1
  exact ⟨{
    domain := W ∩ A.domain
    isOpen := hW.inter A.isOpen
    point_mem := ⟨hpW, A.contains ⟨p.val, hpT⟩⟩
    trace_subset := fun x hx => i.le (htrace x hx)
    func := A.func
    holomorphic := A.holomorphic.mono inter_subset_right
    represents := fun x hx => congrFun hA ⟨⟨x, hx.1⟩, htrace x hx⟩
  }⟩

def scalarFunction (Z : Set X) (U : Opens Z) : ScalarSection (E := E) Z U →+ (X → ℂ) where
  toFun s x := if hx : x ∈ Z then
    if hu : (⟨x, hx⟩ : Z) ∈ U then pointValue Z ⟨x, hx⟩ (s.val ⟨⟨x, hx⟩, hu⟩) else 0
    else 0
  map_zero' := by funext x; dsimp; split_ifs <;> simp
  map_add' a b := by funext x; dsimp; split_ifs <;> simp

@[simp] theorem scalarFunction_at (Z : Set X) (U : Opens Z)
    (s : ScalarSection (E := E) Z U) (p : U) :
    scalarFunction Z U s p.val = pointValue Z p.val (s.val p) := by
  simp only [scalarFunction, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    dite_eq_left p.val.property, dite_eq_left p.property]

theorem scalarFunction_zero_outside (Z : Set X) (U : Opens Z)
    (s : ScalarSection (E := E) Z U) (x : X) (hx : x ∉ ambientCenterRegion Z U) :
    scalarFunction Z U s x = 0 := by
  dsimp [scalarFunction]
  split_ifs with hz hu
  · exact False.elim (hx ⟨⟨x, hz⟩, hu, rfl⟩)
  all_goals rfl

theorem ScalarNearRepresentative.function_eq {Z : Set X} {U : Opens Z}
    {s : ScalarSection (E := E) Z U} {p : U} (A : ScalarNearRepresentative s p)
    (x : X) (hx : x ∈ Z ∩ A.domain) :
    scalarFunction Z U s x = A.func x := by
  have he := congrArg (pointValue (E := E) Z ⟨x, hx.1⟩) (A.represents x hx)
  rw [← scalarFunction_at Z U s ⟨⟨x, hx.1⟩, A.trace_subset x hx⟩] at he
  exact he.symm.trans (by rfl)

theorem scalarFunction_holomorphic (Z : Set X) (U : Opens Z)
    (s : ScalarSection (E := E) Z U) :
    LocallyHolomorphicOnSubset 𝓘(ℂ, E) (ambientCenterRegion Z U) (scalarFunction Z U s) := by
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨A⟩ := s.exists_nearRepresentative ⟨p, hp⟩
  refine ⟨A.domain, A.isOpen, A.point_mem, A.func, A.holomorphic, ?_⟩
  rintro y ⟨⟨r, hr, rfl⟩, hy⟩
  exact (A.function_eq r ⟨r.property, hy⟩).symm

theorem scalarFunction_injective (Z : Set X) (U : Opens Z) :
    Function.Injective (scalarFunction (E := E) Z U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply Subtype.ext
  funext p
  obtain ⟨A⟩ := s.exists_nearRepresentative p
  have hz : ∀ x ∈ Z ∩ A.domain, A.func x = 0 := by
    intro x hx
    rw [← A.function_eq x hx]
    exact congrFun hs x
  rw [← A.represents p.val ⟨p.val.property, A.point_mem⟩]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (scalarPointGerm_mem_center_of_vanishing Z A.domain A.isOpen A.func A.holomorphic hz
      p.val ⟨p.val.property, A.point_mem⟩)

theorem scalarFunction_eqOn_injective (Z : Set X) (U : Opens Z)
    (s t : ScalarSection (E := E) Z U)
    (h : EqOn (scalarFunction Z U s) (scalarFunction Z U t) (ambientCenterRegion Z U)) : s = t := by
  apply scalarFunction_injective Z U
  funext x
  by_cases hx : x ∈ ambientCenterRegion Z U
  · exact h hx
  · rw [scalarFunction_zero_outside Z U s x hx, scalarFunction_zero_outside Z U t x hx]

theorem scalarFunction_restrict (Z : Set X) {U V : Opens Z} (h : U ≤ V)
    (s : ScalarSection (E := E) Z V) :
    EqOn (scalarFunction Z U (scalarRestriction Z (homOfLE h) s))
      (scalarFunction Z V s) (ambientCenterRegion Z U) := by
  rintro x ⟨p, hp, rfl⟩
  rw [scalarFunction_at Z U _ ⟨p, hp⟩, scalarFunction_at Z V s ⟨p, h hp⟩]
  rfl

end
end Ueda.Conormal
