module
public import UedaTypeLinearization.OrdinaryGluing.FlatClasses

/-! The ordinary cocycle construction recovers the exact existing unitary
sheaf presentations and the actual trivial line class. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  (C : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))

def unitaryPresentation (hc : C ⊆ ⋃ j, V j)
    (t : Flat.Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j)) :
    Conormal.UnitarySheafPresentation C V hV
      (Descent.moduleSheaf C (flatOpens C V hV) (flatOrdinaryCocycle C V hV t).val) where
  covers := hc
  basis := Descent.localBasis C _ _ (flatOrdinaryCocycle C V hV t).property
  transition := t
  change j k := by
    refine ⟨(lcUnit C _ (t.val j k)).val, ?_, ?_⟩
    · intro p
      change Ideal.Quotient.mk _ (holomorphicConstant _ _ (t.val j k p : ℂ)) = _
      rw [t.toComplex_on _ j k p.val p.property.1 p.property.2]
      rfl
    · exact Descent.localFrame_overlap C _ _ (flatOrdinaryCocycle C V hV t).property j k

variable {M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (T : Conormal.UnitarySheafPresentation C V hV M)

theorem presentation_cocycle :
    LocalBasisData.cocycle T.basis = flatOrdinaryCocycle C V hV T.transition := by
  apply Subtype.ext
  funext j k
  apply Units.ext
  let U := flatOpens C V hV j ⊓ flatOpens C V hV k
  obtain ⟨c, hc, he⟩ := T.change j k
  have hc' : c = (lcUnit C U (T.transition.val j k)).val := by
    apply Subtype.ext; funext p
    exact (hc p).trans (by rw [T.transition.toComplex_on _ j k p.val p.property.1 p.property.2]; rfl)
  apply (T.basis.equiv k U inf_le_right).injective
  change T.basis.equiv k U inf_le_right
    (Formal.frameChange (A := SectionRing C U)
      (T.basis.equiv j U inf_le_left) (T.basis.equiv k U inf_le_right)).val = _
  refine (Formal.frameChange_one (A := SectionRing C U) _ _).trans ?_
  have hj := T.basis_restrict_one j le_rfl
    (homOfLE (show U ≤ flatOpens C V hV j from inf_le_left))
  have hk := T.basis_restrict_one k le_rfl
    (homOfLE (show U ≤ flatOpens C V hV k from inf_le_right))
  have hframe : T.basis.equiv j U inf_le_left 1 = c • T.basis.equiv k U inf_le_right 1 :=
    hj.symm.trans (he.trans (congrArg (c • ·) hk))
  have hlinear : c • T.basis.equiv k U inf_le_right 1 = T.basis.equiv k U inf_le_right c := by
    simpa only [smul_eq_mul, mul_one] using (T.basis.equiv k U inf_le_right).map_smul c 1 |>.symm
  exact hframe.trans (hlinear.trans (congrArg (T.basis.equiv k U inf_le_right) hc'))

theorem flat_represents :
    flatLineClass C V hV T.covers (Flat.classOf _ T.transition) = T.picardClass := by
  change Cech.toPicardHom C _ _ (Cech.classOf C _ (flatOrdinaryCocycle C V hV T.transition)) = _
  rw [Cech.toPicardHom_apply, ← presentation_cocycle C V hV T]
  exact LocalBasisData.recovered_class T.basis (flatOpens_cover C V hV T.covers) T.locally_free

theorem ordinary_unit_class : Ordinary.classOf C (Ordinary.unitLine C) = 1 := by
  let W : PUnit → Opens C := fun _ => ⊤
  have hc : ∀ p : C, ∃ r, p ∈ W r := fun _ => ⟨PUnit.unit, trivial⟩
  have he := (Cech.class_eq_one_iff_sheafTrivial C W hc (1 : Cech.Cocycle C W)).mp
    (map_one (Cech.classOf C W))
  have h : Ordinary.classOf C (Ordinary.unitLine C) =
      Cech.toLineClass C W hc (Cech.classOf C W 1) := Quotient.sound he
  exact h.trans ((congrArg (Cech.toLineClass C W hc) (map_one (Cech.classOf C W))).trans
    (Cech.toLineClass_one C W hc))

end
end Ueda.OrdinaryGluing
