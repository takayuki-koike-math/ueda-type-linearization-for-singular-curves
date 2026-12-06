module
public import UedaTypeLinearization.CoverConstruction.FlatCocyclePullback
public import Mathlib.Topology.Homotopy.Lifting

/-! The actual covering space glued from a locally constant unitary
cocycle. The fiber carries the discrete topology; the circle used to
parameterize characters retains its ordinary topology elsewhere. -/
@[expose] public section
open Set Topology Bundle
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false

def DiscreteCircle : Type := Circle
instance : CommGroup DiscreteCircle := inferInstanceAs (CommGroup Circle)
instance : TopologicalSpace DiscreteCircle := ⊥
instance : DiscreteTopology DiscreteCircle := ⟨rfl⟩
instance : IsTopologicalGroup DiscreteCircle := inferInstance

def discreteCircleEquiv : DiscreteCircle ≃* Circle := MulEquiv.refl _

variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j)

def Cocycle.discreteCoord (t : Cocycle V) (i j : J) (x : Z)
    (z : DiscreteCircle) : DiscreteCircle := by
  classical
  exact if h : x ∈ V i ∩ V j then (show DiscreteCircle from t.val j i ⟨x, h.2, h.1⟩) * z
    else z

theorem Cocycle.discreteCoord_on (t : Cocycle V) (i j : J) (x : Z)
    (hi : x ∈ V i) (hj : x ∈ V j) (z : DiscreteCircle) :
    t.discreteCoord V i j x z = (show DiscreteCircle from t.val j i ⟨x, hj, hi⟩) * z := by
  classical
  exact dif_pos ⟨hi, hj⟩

theorem Cocycle.discreteCoord_continuousOn (t : Cocycle V) (i j : J) :
    ContinuousOn (fun p : Z × DiscreteCircle => t.discreteCoord V i j p.1 p.2)
      ((V i ∩ V j) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_restrict]
  have hl : IsLocallyConstant (fun x : ↥(V i ∩ V j) =>
      (show DiscreteCircle from t.val j i ⟨x.val, x.property.2, x.property.1⟩)) :=
    (t.val j i).isLocallyConstant.comp_continuous
      (continuous_subtype_val.subtype_mk _)
  have hp : Continuous (fun p : ↥((V i ∩ V j) ×ˢ (univ : Set DiscreteCircle)) =>
      (⟨p.val.1, p.property.1⟩ : ↥(V i ∩ V j))) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  exact ((hl.continuous.comp hp).mul
    (continuous_snd.comp continuous_subtype_val)).congr (fun p =>
      (t.discreteCoord_on V i j p.val.1 p.property.1.1 p.property.1.2 p.val.2).symm)

def Cocycle.coveringCore (t : Cocycle V) : FiberBundleCore J Z DiscreteCircle where
  baseSet := V
  isOpen_baseSet := hV
  indexAt x := (hc x).choose
  mem_baseSet_at x := (hc x).choose_spec
  coordChange := t.discreteCoord V
  coordChange_self i x hx z := by
    rw [t.discreteCoord_on V i i x hx hx]
    change (t.val i i ⟨x, hx, hx⟩ * (show Circle from z) : Circle) = (show Circle from z)
    rw [t.diagonal V i x hx, one_mul]
  continuousOn_coordChange := t.discreteCoord_continuousOn V
  coordChange_comp i j k x hx z := by
    rw [t.discreteCoord_on V j k x hx.1.2 hx.2,
      t.discreteCoord_on V i j x hx.1.1 hx.1.2,
      t.discreteCoord_on V i k x hx.1.1 hx.2]
    change (t.val k j _ * (t.val j i _ * (show Circle from z)) : Circle) =
      t.val k i _ * (show Circle from z)
    rw [← mul_assoc, t.law V k j i x hx.2 hx.1.2 hx.1.1]

theorem Cocycle.coveringCore_isCoveringMap (t : Cocycle V) :
    IsCoveringMap (t.coveringCore V hV hc).proj :=
  FiberBundle.isCoveringMap

def Cocycle.monodromyPermutation (t : Cocycle V) (x : Z) :
    FundamentalGroup Z x →* Equiv.Perm ((t.coveringCore V hV hc).proj ⁻¹' {x}) :=
  (t.coveringCore_isCoveringMap V hV hc).monodromyPerm x

theorem Cocycle.discreteCoord_mul (t : Cocycle V) (i j : J) (x : Z)
    (z c : DiscreteCircle) :
    t.discreteCoord V i j x (z * c) = t.discreteCoord V i j x z * c := by
  classical
  simp only [discreteCoord]
  split_ifs <;> simp only [mul_assoc]

end
end Ueda.Flat
