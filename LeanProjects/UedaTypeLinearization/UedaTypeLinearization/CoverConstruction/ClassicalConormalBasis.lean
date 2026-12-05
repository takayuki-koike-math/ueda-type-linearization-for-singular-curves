module

public import UedaTypeLinearization.CoverConstruction.FrameNaturalBasis

/-! Ordinary reduced local equations produce natural bases without a flatness premise. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

namespace Conormal
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {p : C}

namespace DefiningEquationAt
variable (D : DefiningEquationAt (E := E) C p) (hthin : interior C = ∅)

def representative : Representative (E := E) C (centerOpen C D.domain D.isOpen) where
  domain := D.domain
  isOpen := D.isOpen
  contains q := q.property
  func := D.func
  holomorphic := D.holomorphic
  vanishes := D.vanishes

include hthin in
theorem germ_cancel (q : centerOpen C D.domain D.isOpen) :
    Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, E) ({(q.val : X)} : Set X) =>
      a * Main.scalarPointGerm D.domain D.isOpen D.func D.holomorphic q.val q.property) :=
  Main.scalarPointGerm_mul_injective_of_empty_interior C D.domain hthin D.isOpen D.func
    D.holomorphic (fun x hx hxc hz => hxc ((D.zero_iff x hx).mp hz)) q.val q.property

def frame : Frame (E := E) C (centerOpen C D.domain D.isOpen) :=
  Frame.ofRegularRepresentative D.representative
    (fun q => D.generates q.val ⟨q.val.property, q.property⟩) (D.germ_cancel hthin)

theorem frame_section : (D.frame hthin).section_ = D.representative.toSection := rfl

end DefiningEquationAt

def equationCover (D : ∀ p : C, DefiningEquationAt (E := E) C p) : C → Opens C :=
  fun p => centerOpen C (D p).domain (D p).isOpen

theorem equationCover_covers (D : ∀ p : C, DefiningEquationAt (E := E) C p) :
    ∀ q : C, ∃ p, q ∈ equationCover D p := fun q => ⟨q, (D q).point_mem⟩

def equationNaturalBasis (D : ∀ p : C, DefiningEquationAt (E := E) C p)
    (hthin : interior C = ∅) : NaturalBasis (E := E) C (equationCover D) :=
  framesNaturalBasis (fun p => (D p).frame hthin) (fun p => (D p).toPrincipal)

theorem normal_hom_from_equations (D : ∀ p : C, DefiningEquationAt (E := E) C p)
    (hthin : interior C = ∅) (U : Opens C) :
    Function.Bijective (normalToFunctional (E := E) C (U := U)) :=
  (equationNaturalBasis D hthin).normalToFunctional_bijective
    (fun p => (D p).toPrincipal) (equationCover_covers D) U

end Conormal

namespace Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  (C : Set X) (hC : ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

include hC hCartier hReduced in
theorem reduced_curve_empty_interior : interior C = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  let q : C := ⟨p, interior_subset hp⟩
  let D := (hCartier C hC q).some
  have hr := hReduced C hC D.domain D.isOpen D.func D.holomorphic p
    ⟨q.property, D.point_mem⟩ (D.generates p ⟨q.property, D.point_mem⟩)
  apply hr.not_eventually_zero
  have hO : IsOpen (D.domain ∩ interior C) := D.isOpen.inter isOpen_interior
  have hpO : p ∈ D.domain ∩ interior C := ⟨D.point_mem, hp⟩
  filter_upwards [(Extension.isOpen_surfaceChartDomain p hO).mem_nhds
    (Extension.zero_mem_surfaceChartDomain p hpO)] with z hz
  exact D.vanishes _ ⟨interior_subset hz.2.2, hz.2.1⟩

def classicalEquationFamily : ∀ p : C, Conormal.DefiningEquationAt (E := ℂ × ℂ) C p :=
  fun p => (hCartier C hC p).some

def classicalConormalBasis : Conormal.NaturalBasis (E := ℂ × ℂ) C
    (Conormal.equationCover (classicalEquationFamily C hC hCartier)) :=
  Conormal.equationNaturalBasis (classicalEquationFamily C hC hCartier)
    (reduced_curve_empty_interior C hC hCartier hReduced)

include hC hCartier hReduced in
theorem classical_normal_is_dual (U : Opens C) :
    Function.Bijective (Conormal.normalToFunctional (E := ℂ × ℂ) C (U := U)) :=
  Conormal.normal_hom_from_equations (classicalEquationFamily C hC hCartier)
    (reduced_curve_empty_interior C hC hCartier hReduced) U

end Geometry
end
end Ueda
