module

public import UedaTypeLinearization.FormalPicardAssembly

/-! Natural bases of the actual conormal module sheaf induce bases in every I_p/I_p². -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option Elab.async false
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X)

theorem scalar_exists_value (p : C) (a : PointRing (E := E) C p) :
    ∃ (U : Opens C) (hp : p ∈ U) (s : ScalarSection (E := E) C U), s.val ⟨p, hp⟩ = a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨f, hrep, hhol⟩ := a.property
  have hh : ∀ᶠ q in 𝓝 (p : X), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f q := by
    simpa only [nhdsSet_singleton] using hhol
  obtain ⟨V, hsub, hV, hp⟩ := mem_nhds_iff.mp hh
  let U := centerOpen C V hV
  let A : ScalarRepresentative (E := E) C U := {
    domain := V, isOpen := hV, contains := fun q => q.property, func := f,
    holomorphic := fun q hq => (hsub hq).contMDiffWithinAt }
  let s : ScalarSection (E := E) C U :=
    ⟨A.value, TopCat.PrelocalPredicate.sheafifyOf (P := scalarPrelocal (E := E) C) ⟨A, rfl⟩⟩
  refine ⟨U, hp, s, ?_⟩
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ a
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  exact hrep

abbrev NaturalBasis (W : R → Opens C) :=
  Formal.LocalBasisData (scalarRingPresheaf (E := E) C) (modulePresheaf (E := E) C) W

namespace NaturalBasis
variable {C} {W : R → Opens C} (B : NaturalBasis (E := E) C W)

def generator (r : R) : Section (E := E) C (W r) := B.equiv r (W r) le_rfl 1

theorem equiv_value (r : R) (U : Opens C) (hU : U ≤ W r)
    (a : ScalarSection (E := E) C U) (p : U) :
    (B.equiv r U hU a).val p = a.val p • (B.generator r).val ⟨p.val, hU p.property⟩ := by
  have he : B.equiv r U hU a = a • B.equiv r U hU 1 := by
    simpa only [smul_eq_mul, mul_one] using (B.equiv r U hU).map_smul a 1
  have hg : sectionRestriction C (homOfLE hU) (B.generator r) = B.equiv r U hU 1 :=
    (B.natural r le_rfl (homOfLE hU) 1).trans
      (congrArg (B.equiv r U hU) (map_one (scalarRestriction (E := E) C (homOfLE hU))))
  exact (congrArg (fun s : Section (E := E) C U => s.val p) he).trans
    (congrArg (a.val p • ·) (congrArg (fun s : Section (E := E) C U => s.val p) hg).symm)

def pointMap (r : R) (p : W r) :
    PointRing (E := E) C p.val →ₗ[PointRing (E := E) C p.val] PointModule (E := E) C p.val where
  toFun a := a • (B.generator r).val p
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem pointMap_surjective (r : R) (p : W r) : Function.Surjective (B.pointMap r p) := by
  intro v
  obtain ⟨V, hV, hp, f, hf, hz, hv⟩ := exists_representative_of_pointClass C p.val v
  let A : Representative (E := E) C (centerOpen C V hV) := {
    domain := V, isOpen := hV, contains := fun q => q.property,
    func := f, holomorphic := hf, vanishes := hz }
  let U := centerOpen C V hV ⊓ W r
  let s : Section (E := E) C U := sectionRestriction C (homOfLE inf_le_left) A.toSection
  let a := (B.equiv r U inf_le_right).symm s
  let q : U := ⟨p.val, hp, p.property⟩
  refine ⟨a.val q, ?_⟩
  exact (B.equiv_value r U inf_le_right a q).symm.trans
    ((congrArg (fun t : Section (E := E) C U => t.val q)
      ((B.equiv r U inf_le_right).apply_symm_apply s)).trans hv)

variable (D : ∀ p : C, PrincipalEquationAt (E := E) C p)

include D in
theorem pointMap_zero (r : R) (p : W r) (a : PointRing (E := E) C p.val)
    (ha : B.pointMap r p a = 0) : a = 0 := by
  obtain ⟨V, hpV, s, hs⟩ := scalar_exists_value C p.val a
  let U := V ⊓ W r
  let u : ScalarSection (E := E) C U := scalarRestriction C (homOfLE inf_le_left) s
  let q : U := ⟨p.val, hpV, p.property⟩
  let v : Section (E := E) C U := B.equiv r U inf_le_right u
  have hv : v.val q = (0 : Section (E := E) C U).val q :=
    (B.equiv_value r U inf_le_right u q).trans ((congrArg (· • (B.generator r).val p) hs).trans ha)
  obtain ⟨O, hO, hpO, hOU, _, he⟩ := v.eq_near_of_value_eq 0 p.val q.property q.property (D p.val) hv
  let T := centerOpen C O hO
  let j : T ⟶ U := homOfLE (fun p hp => hOU p ⟨p.property, hp⟩)
  have hv0 : sectionRestriction C j v = 0 := by
    apply Subtype.ext
    funext z
    exact he z.val ⟨z.val.property, z.property⟩
  have hu0 : scalarRestriction C j u = 0 := by
    apply (B.equiv r T (j.le.trans inf_le_right)).injective
    exact (B.natural r inf_le_right j u).symm.trans
      (hv0.trans (map_zero (B.equiv r T (j.le.trans inf_le_right))).symm)
  exact hs.symm.trans (congrArg (fun c : ScalarSection (E := E) C T => c.val ⟨p.val, hpO⟩) hu0)

include D in
theorem pointMap_injective (r : R) (p : W r) : Function.Injective (B.pointMap r p) := by
  intro a b h
  apply sub_eq_zero.mp
  apply B.pointMap_zero D r p (a - b)
  rw [map_sub, h, sub_self]

def pointEquiv (r : R) (p : W r) :
    PointRing (E := E) C p.val ≃ₗ[PointRing (E := E) C p.val] PointModule (E := E) C p.val :=
  LinearEquiv.ofBijective (B.pointMap r p) ⟨B.pointMap_injective D r p, B.pointMap_surjective r p⟩

def frame (r : R) : Frame (E := E) C (W r) where
  section_ := B.generator r
  atPoint := B.pointEquiv D r
  basis p := (one_smul (PointRing (E := E) C p.val) ((B.generator r).val p)).symm

theorem frame_section (r : R) : (B.frame D r).section_ = B.equiv r (W r) le_rfl 1 := rfl

end NaturalBasis
end
end Ueda.Conormal
