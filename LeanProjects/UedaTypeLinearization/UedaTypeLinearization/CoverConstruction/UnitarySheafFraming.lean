module

public import UedaTypeLinearization.CoverConstruction.ConormalNaturalBasis

/-! A unitary flat presentation of a module sheaf transports to actual conormal frames. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

def transportLocalBasis {Y R : Type} [TopologicalSpace Y]
    {Q : TopCat.Sheaf RingCat (TopCat.of Y)} {M N : SheafOfModules.{0} Q}
    {W : R → Opens Y} (B : Formal.LocalBasisData Q.obj M.val W) (e : M ≅ N) :
    Formal.LocalBasisData Q.obj N.val W where
  equiv r U hU := (B.equiv r U hU).trans
    (((SheafOfModules.evaluation (R := Q) (op U)).mapIso e).toLinearEquiv)
  natural r U V hV i a :=
    (PresheafOfModules.naturality_apply e.hom.val i.op (B.equiv r V hV a)).symm.trans
      (congrArg (e.hom.val.app (op U)) (B.natural r hV i a))

def moduleSectionSMul {Y : Type} [TopologicalSpace Y]
    {Q : (Opens Y)ᵒᵖ ⥤ RingCat} (M : PresheafOfModules Q) (U : (Opens Y)ᵒᵖ)
    (c : Q.obj U) (m : M.obj U) : M.obj U := c • m

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))

/-- Ordinary local unitary trivializations of a module sheaf over O_C.
No pointwise cotangent frame or ambient normal defining function is supplied. -/
structure UnitarySheafPresentation (M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)) where
  covers : C ⊆ ⋃ a, V a
  basis : Formal.LocalBasisData (scalarRingPresheaf (E := ℂ × ℂ) C) M.val
    (fun a => centerOpen C (V a) (hV a))
  transition : Flat.Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a)
  change : ∀ a b, ∃ c : ScalarSection (E := ℂ × ℂ) C
      (centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b)),
    (∀ p, c.val p = Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)
        (transition.toComplex _ a b p.val))) ∧
    M.val.map (homOfLE (show centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b) ≤
      centerOpen C (V a) (hV a) from inf_le_left)).op
      (basis.equiv a _ le_rfl 1) =
    moduleSectionSMul M.val (op (centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b))) c
    (M.val.map (homOfLE (show centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b) ≤
      centerOpen C (V b) (hV b) from inf_le_right)).op (basis.equiv b _ le_rfl 1) :
        M.val.obj (op (centerOpen C (V a) (hV a) ⊓ centerOpen C (V b) (hV b))))

namespace UnitarySheafPresentation
variable {C V hV} {M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}
  (F : UnitarySheafPresentation C V hV M) (e : M ≅ moduleSheaf (E := ℂ × ℂ) C)

def conormalBasis : NaturalBasis (E := ℂ × ℂ) C (fun a => centerOpen C (V a) (hV a)) :=
  transportLocalBasis F.basis e

variable (D : ∀ p : C, PrincipalEquationAt (E := ℂ × ℂ) C p)

def frames (a : Λ) : Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)) :=
  (F.conormalBasis e).frame D a

theorem generator_change (a b : Λ) (p : C) (ha : (p : X) ∈ V a) (hb : (p : X) ∈ V b) :
    ((F.conormalBasis e).generator a).val ⟨p, ha⟩ =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
          (F.transition.toComplex _ a b p))) • ((F.conormalBasis e).generator b).val ⟨p, hb⟩ := by
  obtain ⟨c, hc, ht⟩ := F.change a b
  let Wa := centerOpen C (V a) (hV a)
  let Wb := centerOpen C (V b) (hV b)
  let O := Wa ⊓ Wb
  let ia : O ⟶ Wa := homOfLE inf_le_left
  let ib : O ⟶ Wb := homOfLE inf_le_right
  have hres : sectionRestriction C ia ((F.conormalBasis e).generator a) =
      c • sectionRestriction C ib ((F.conormalBasis e).generator b) :=
    (PresheafOfModules.naturality_apply e.hom.val ia.op (F.basis.equiv a Wa le_rfl 1)).symm.trans
      ((congrArg (e.hom.val.app (op O)) ht).trans
        (((e.hom.val.app (op O)).hom.map_smul c _).trans
          (congrArg (c • ·) (PresheafOfModules.naturality_apply e.hom.val ib.op
            (F.basis.equiv b Wb le_rfl 1)))))
  let q : O := ⟨p, ha, hb⟩
  exact (congrArg (fun s : Section (E := ℂ × ℂ) C O => s.val q) hres).trans
    (congrArg (· • ((F.conormalBasis e).generator b).val ⟨p, hb⟩) (hc q))

def centerFraming : CenterFlatFraming C V hV (F.frames e D) where
  transition := F.transition
  frame a b p ha hb :=
    (congrArg (fun z => (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
          (F.transition.toComplex _ a b p))) • z)
      ((F.frames e D b).basis ⟨p, hb⟩).symm).trans
        ((F.generator_change e a b p ha hb).symm.trans ((F.frames e D a).basis ⟨p, ha⟩))

def normalClass : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a) :=
  Flat.classOf _ F.transition⁻¹

theorem center_normal_class : (F.centerFraming e D).normalClass = F.normalClass := rfl

theorem exists_ambient_extension (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C) :
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R),
      Nonempty (FlatFraming C H.domain H.isOpen ((F.centerFraming e D).extendedFrames H)) := by
  obtain ⟨R, hR, ⟨H⟩⟩ := (F.centerFraming e D).exists_extension hExtension hC hcompact F.covers
  exact ⟨R, hR, H, ⟨(F.centerFraming e D).extendedFraming H⟩⟩

theorem extended_normal_torsion {R : Type}
    (H : Flat.NeighborhoodCocycleExtension C V F.transition R) (m : ℕ) :
    F.normalClass ^ m = 1 ↔ ((F.centerFraming e D).extendedFraming H).normalClass ^ m = 1 :=
  (F.centerFraming e D).extended_torsion_iff H m

end UnitarySheafPresentation
end Conormal
end
end Ueda
