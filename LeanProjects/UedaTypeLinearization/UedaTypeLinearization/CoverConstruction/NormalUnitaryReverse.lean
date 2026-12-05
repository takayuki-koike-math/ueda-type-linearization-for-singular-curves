module

public import UedaTypeLinearization.CoverConstruction.NormalBasisDualization

/-! A unitary presentation of the actual normal sheaf yields a conormal presentation. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem dual_frame_transition_reflect {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F G : R ≃ₗ[R] M) (a b : R) (hab : b * a = 1)
    (h : F.symm.toLinearMap = a • G.symm.toLinearMap) : F 1 = b • G 1 := by
  apply F.symm.injective
  have hh := LinearMap.congr_fun h (G 1)
  change F.symm (G 1) = a * G.symm (G 1) at hh
  rw [G.symm_apply_apply, mul_one] at hh
  rw [F.symm_apply_apply, F.symm.map_smul, hh, smul_eq_mul, hab]

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {M N : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}

namespace UnitarySheafPresentation
variable (F : UnitarySheafPresentation C V hV M)

def transport (e : M ≅ N) : UnitarySheafPresentation C V hV N where
  covers := F.covers
  basis := transportLocalBasis F.basis e
  transition := F.transition
  change a b := by
    obtain ⟨c, hc, ht⟩ := F.change a b
    let Wa := centerOpen C (V a) (hV a)
    let Wb := centerOpen C (V b) (hV b)
    let O := Wa ⊓ Wb
    let ia : O ⟶ Wa := homOfLE inf_le_left
    let ib : O ⟶ Wb := homOfLE inf_le_right
    refine ⟨c, hc, ?_⟩
    exact (PresheafOfModules.naturality_apply e.hom.val ia.op (F.basis.equiv a Wa le_rfl 1)).symm.trans
      ((congrArg (e.hom.val.app (op O)) ht).trans
        (((e.hom.val.app (op O)).hom.map_smul c _).trans
          (congrArg (moduleSectionSMul N.val (op O) c)
            (PresheafOfModules.naturality_apply e.hom.val ib.op (F.basis.equiv b Wb le_rfl 1)))))

variable (e : M ≅ normalModuleSheaf (E := ℂ × ℂ) C)
  (hdual : Biduality (E := ℂ × ℂ) C)
  (D : ∀ p : C, PrincipalEquationAt (E := ℂ × ℂ) C p)

def normalLocalBasis : NormalNaturalBasis (E := ℂ × ℂ) C (fun a => centerOpen C (V a) (hV a)) :=
  (F.transport e).basis

def recoveredConormalBasis : NaturalBasis (E := ℂ × ℂ) C (fun a => centerOpen C (V a) (hV a)) :=
  (F.normalLocalBasis e).conormalBasis hdual

theorem normalGenerator_covector (a : Λ) (p : centerOpen C (V a) (hV a)) :
    ((F.normalLocalBasis e).equiv a _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val p =
      ((F.recoveredConormalBasis e hdual).pointEquiv D a p).symm.toLinearMap := by
  let G := F.normalLocalBasis e
  let B := F.recoveredConormalBasis e hdual
  have hp : ((G.equiv a _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val p)
      ((B.generator a).val p) = 1 :=
    congrArg (fun c : ScalarSection (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)) => c.val p)
      (G.dualCoefficient_dualSection hdual a _ le_rfl 1)
  apply LinearMap.ext
  intro v
  obtain ⟨z, rfl⟩ := (B.pointEquiv D a p).surjective v
  change ((G.equiv a _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val p)
    (z • (B.generator a).val p) = (B.pointEquiv D a p).symm (B.pointEquiv D a p z)
  rw [map_smul, hp, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

theorem normalGenerator_change (a b : Λ) (p : C) (ha : (p : X) ∈ V a) (hb : (p : X) ∈ V b) :
    ((F.normalLocalBasis e).equiv a _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val ⟨p, ha⟩ =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (F.transition.toComplex _ a b p))) •
      ((F.normalLocalBasis e).equiv b _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val ⟨p, hb⟩ := by
  obtain ⟨c, hc, ht⟩ := (F.transport e).change a b
  exact (congrArg (fun s : NormalSection (E := ℂ × ℂ) C
    (centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b)) => s.val ⟨p, ha, hb⟩) ht).trans
      (congrArg (· • ((F.normalLocalBasis e).equiv b _ le_rfl 1 : NormalSection (E := ℂ × ℂ) C _).val
        ⟨p, hb⟩) (hc ⟨p, ha, hb⟩))

include D in
theorem recovered_generator_change (a b : Λ) (p : C) (ha : (p : X) ∈ V a) (hb : (p : X) ∈ V b) :
    ((F.recoveredConormalBasis e hdual).generator a).val ⟨p, ha⟩ =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) ((F.transition.toComplex _ a b p)⁻¹))) •
      ((F.recoveredConormalBasis e hdual).generator b).val ⟨p, hb⟩ := by
  let B := F.recoveredConormalBasis e hdual
  have hcov := (F.normalGenerator_covector e hdual D a ⟨p, ha⟩).symm.trans
    ((F.normalGenerator_change e a b p ha hb).trans
      (congrArg (fun f => (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (F.transition.toComplex _ a b p))) • f)
        (F.normalGenerator_covector e hdual D b ⟨p, hb⟩)))
  have hne : F.transition.toComplex _ a b p ≠ 0 := by
    intro hz
    have hu := F.transition.toComplex_unit _ a b p
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  have ht := dual_frame_transition_reflect (B.pointEquiv D a ⟨p, ha⟩) (B.pointEquiv D b ⟨p, hb⟩)
    _ (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) ((F.transition.toComplex _ a b p)⁻¹)))
    (by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hne, map_one, map_one]) hcov
  exact ((B.frame D a).basis ⟨p, ha⟩).trans
    (ht.trans (congrArg (fun v =>
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
          ((F.transition.toComplex _ a b p)⁻¹))) • v) ((B.frame D b).basis ⟨p, hb⟩).symm))

def recoveredPresentation : UnitarySheafPresentation C V hV (moduleSheaf (E := ℂ × ℂ) C) where
  covers := F.covers
  basis := F.recoveredConormalBasis e hdual
  transition := F.transition⁻¹
  change a b := by
    obtain ⟨c, hc, _⟩ := F.change b a
    let Wa := centerOpen C (V a) (hV a)
    let Wb := centerOpen C (V b) (hV b)
    let i : Wa ⊓ Wb ⟶ Wb ⊓ Wa := homOfLE (le_of_eq (inf_comm Wa Wb))
    let d := scalarRestriction C i c
    have hd : ∀ p : (Wa ⊓ Wb : Opens C), d.val p =
        Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)
            ((F.transition.toComplex _ a b p.val)⁻¹)) := by
      intro p
      exact (hc ⟨p.val, p.property.2, p.property.1⟩).trans
        (congrArg (fun z => Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) z))
          (F.transition.complex_reverse a b p.val p.property.1 p.property.2))
    refine ⟨d, ?_, ?_⟩
    · intro p
      exact (hd p).trans (congrArg (fun z =>
        Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) z))
          (F.transition.complex_inv a b p.val).symm)
    · apply Subtype.ext
      funext p
      exact (F.recovered_generator_change e hdual D a b p.val p.property.1 p.property.2).trans
        (congrArg (· • ((F.recoveredConormalBasis e hdual).generator b).val
          ⟨p.val, p.property.2⟩) (hd p).symm)

theorem recovered_normal_class : (F.recoveredPresentation e hdual D).normalClass =
    Flat.classOf _ F.transition := by
  change Flat.classOf _ (F.transition⁻¹)⁻¹ = _
  rw [inv_inv]

end UnitarySheafPresentation
end Conormal
end
end Ueda
