module

public import UedaTypeLinearization.CoverConstruction.ConormalSheafStalks

/-! A frame of the constructed conormal sheaf is lifted on a whole open
neighbourhood, as a nowhere-zero holomorphic multiple of an ordinary
defining equation. The multiplier and the neighbourhood are outputs. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- Ordinary local geometry before any prescribed frame is chosen.
The defining equation generates the actual centre ideals throughout its
domain and has exactly the given centre as zero set there. -/
structure DefiningEquationAt (Z : Set X) (p : Z) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : (p : X) ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  zero_iff : ∀ q ∈ domain, func q = 0 ↔ q ∈ Z
  generates : ∀ q (hq : q ∈ Z ∩ domain),
    Ideal.span {Main.scalarPointGerm domain isOpen func holomorphic q hq.2} =
      centerStalkIdeal 𝓘(ℂ, E) Z q

namespace DefiningEquationAt
variable {Z : Set X} {p : Z} (D : DefiningEquationAt (E := E) Z p)

theorem vanishes : ∀ q ∈ Z ∩ D.domain, D.func q = 0 :=
  fun q hq => (D.zero_iff q hq.2).mpr hq.1

def toPrincipal : PrincipalEquationAt (E := E) Z p where
  domain := D.domain
  isOpen := D.isOpen
  point_mem := D.point_mem
  func := D.func
  holomorphic := D.holomorphic
  vanishes := D.vanishes
  generates := D.generates p ⟨p.property, D.point_mem⟩

def restrict (V : Set X) (hV : IsOpen V) (hp : (p : X) ∈ V) :
    DefiningEquationAt (E := E) Z p where
  domain := D.domain ∩ V
  isOpen := D.isOpen.inter hV
  point_mem := ⟨D.point_mem, hp⟩
  func := D.func
  holomorphic := D.holomorphic.mono inter_subset_left
  zero_iff q hq := D.zero_iff q hq.1
  generates q hq := D.generates q ⟨hq.1, hq.2.1⟩

theorem normal_vanishes (A : UnitMultipleNeighborhood (E := E) D.domain (p : X)) :
    ∀ q ∈ Z ∩ A.domain, A.normalFunction D.func q = 0 := by
  intro q hq
  simp only [UnitMultipleNeighborhood.normalFunction, D.vanishes q ⟨hq.1, A.subset hq.2⟩, mul_zero]

def liftedClass (A : UnitMultipleNeighborhood (E := E) D.domain (p : X))
    (q : X) (hq : q ∈ Z ∩ A.domain) : (centerStalkIdeal 𝓘(ℂ, E) Z q).Cotangent :=
  conormalClassOfFunction Z A.domain A.isOpen (A.normalFunction D.func)
    (A.normal_holomorphic D.func D.holomorphic) (D.normal_vanishes A) q hq

end DefiningEquationAt

/-- Output of simultaneous local lifting: the same prescribed frame is
induced at every centre point of the output neighbourhood. -/
structure FrameLift {Z : Set X} {U : Opens Z} (F : Frame (E := E) Z U)
    (p : U) (D : DefiningEquationAt (E := E) Z p.val) where
  unit : UnitMultipleNeighborhood (E := E) D.domain (p.val : X)
  trace_subset : ∀ q (hq : q ∈ Z ∩ unit.domain), (⟨q, hq.1⟩ : Z) ∈ U
  induces : ∀ q (hq : q ∈ Z ∩ unit.domain),
    D.liftedClass unit q hq = F.atPoint ⟨⟨q, hq.1⟩, trace_subset q hq⟩ 1

theorem exists_frameLift {Z : Set X} {U : Opens Z}
    (F : Frame (E := E) Z U) (p : U) (D : DefiningEquationAt (E := E) Z p.val) :
    Nonempty (FrameLift F p D) := by
  obtain ⟨A, hmem, hA⟩ := exists_local_generator_inducing_conormal_frame
    Z D.domain D.isOpen D.func D.holomorphic p.val ⟨p.val.property, D.point_mem⟩
    (D.generates p.val ⟨p.val.property, D.point_mem⟩) (F.atPoint p)
  let V := centerOpen Z A.domain A.isOpen
  let R : Representative (E := E) Z V := {
    domain := A.domain
    isOpen := A.isOpen
    contains q := q.property
    func := A.normalFunction D.func
    holomorphic := A.normal_holomorphic D.func D.holomorphic
    vanishes := D.normal_vanishes A
  }
  have hstart : R.toSection.val ⟨p.val, A.point_mem⟩ = F.section_.val p :=
    hA.trans (F.basis p).symm
  obtain ⟨W, hW, hpW, _hWV, hWU, hlocal⟩ :=
    R.toSection.eq_near_of_value_eq F.section_ p.val A.point_mem p.property D.toPrincipal hstart
  let B : UnitMultipleNeighborhood (E := E) D.domain (p.val : X) := {
    domain := A.domain ∩ W
    isOpen := A.isOpen.inter hW
    point_mem := ⟨A.point_mem, hpW⟩
    subset := inter_subset_left.trans A.subset
    factor := A.factor
    holomorphic := A.holomorphic.mono inter_subset_left
    nonzero := fun q hq => A.nonzero q hq.1
  }
  refine ⟨{
    unit := B
    trace_subset := fun q hq => hWU q ⟨hq.1, hq.2.2⟩
    induces := ?_
  }⟩
  intro q hq
  exact (hlocal q ⟨hq.1, hq.2.2⟩).trans (F.basis _)

namespace FrameLift
variable {Z : Set X} {U : Opens Z} {F : Frame (E := E) Z U}
  {p : U} {D : DefiningEquationAt (E := E) Z p.val} (L : FrameLift F p D)

theorem generates (q : X) (hq : q ∈ Z ∩ L.unit.domain) :
    Ideal.span {L.unit.normalGerm D.func D.holomorphic q hq.2} = centerStalkIdeal 𝓘(ℂ, E) Z q :=
  L.unit.generates Z D.isOpen D.func D.holomorphic D.generates q hq

theorem zero_iff (q : X) (hq : q ∈ L.unit.domain) :
    L.unit.normalFunction D.func q = 0 ↔ q ∈ Z := L.unit.zero_iff Z D.func D.zero_iff q hq

end FrameLift
end
end Ueda.Conormal
