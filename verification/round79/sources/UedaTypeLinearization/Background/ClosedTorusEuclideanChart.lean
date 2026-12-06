module
public import UedaTypeLinearization.Background.ClosedAddSubgroupLocalLinear

/-! An explicit locally additive, locally isometric Euclidean chart on
every closed subgroup of a finite torus. The inherited L² quotient
metric is retained throughout; no Lie or metric premise is added. -/
@[expose] public section
open Set Topology
namespace Ueda.FlatTorus
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable (n : ℕ)

def torusExp : EuclideanSpace ℝ (Fin n) →+ Torus n where
  toFun x := WithLp.toLp 2 (fun i => (x.ofLp i : UnitAddCircle))
  map_zero' := by ext i; rfl
  map_add' x y := by ext i; rfl

theorem torusExp_continuous : Continuous (torusExp n) := by
  apply (PiLp.homeomorph 2 (fun _ : Fin n => UnitAddCircle)).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun x : EuclideanSpace ℝ (Fin n) => (x.ofLp i : UnitAddCircle))
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

theorem torusExp_eq_inverse : (torusExp n : _ → _) = (torusChart n).symm := by
  funext x
  ext i
  rfl

variable {n} (H : AddSubgroup (Torus n)) (hH : IsClosed (H : Set (Torus n)))

def liftedSubgroup : AddSubgroup (EuclideanSpace ℝ (Fin n)) := H.comap (torusExp n)

include hH in
theorem liftedSubgroup_closed : IsClosed (liftedSubgroup H : Set (EuclideanSpace ℝ (Fin n))) :=
  hH.preimage (torusExp_continuous n)

def subgroupVectorSpace : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  vectorPart (liftedSubgroup H)

def subgroupRadius : ℝ :=
  (closed_subgroup_locally_vector (liftedSubgroup H) (liftedSubgroup_closed H hH)).choose

theorem subgroupRadius_pos : 0 < subgroupRadius H hH :=
  (closed_subgroup_locally_vector (liftedSubgroup H) (liftedSubgroup_closed H hH)).choose_spec.1

theorem small_lift_iff_vector (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < subgroupRadius H hH) :
    x ∈ liftedSubgroup H ↔ x ∈ subgroupVectorSpace H :=
  (closed_subgroup_locally_vector (liftedSubgroup H) (liftedSubgroup_closed H hH)).choose_spec.2 x hx

def subgroupLogSource : Set H :=
  {x | x.val ∈ (torusChart n).source ∧ ‖torusChart n x.val‖ < subgroupRadius H hH}

def subgroupExpTarget : Set (subgroupVectorSpace H) :=
  {v | v.val ∈ (torusChart n).target ∧ ‖v.val‖ < subgroupRadius H hH}

theorem log_mem_vector {x : H} (hx : x ∈ subgroupLogSource H hH) :
    torusChart n x.val ∈ subgroupVectorSpace H := by
  apply (small_lift_iff_vector H hH _ hx.2).mp
  change torusExp n (torusChart n x.val) ∈ H
  rw [torusExp_eq_inverse, (torusChart n).left_inv hx.1]
  exact x.property

def subgroupLog (x : H) : subgroupVectorSpace H :=
  (subgroupVectorSpace H).orthogonalProjectionOnto (torusChart n x.val)

def subgroupExp (v : subgroupVectorSpace H) : H :=
  ⟨torusExp n v.val, vectorPart_le (liftedSubgroup H) v.property⟩

theorem subgroupLog_coe {x : H} (hx : x ∈ subgroupLogSource H hH) :
    (subgroupLog H x).val = torusChart n x.val := by
  change (subgroupVectorSpace H).starProjection _ = _
  exact (subgroupVectorSpace H).starProjection_eq_self_iff.mpr (log_mem_vector H hH hx)

def subgroupChart : OpenPartialHomeomorph H (subgroupVectorSpace H) where
  toFun := subgroupLog H
  invFun := subgroupExp H
  source := subgroupLogSource H hH
  target := subgroupExpTarget H hH
  map_source' x hx := by
    change (subgroupLog H x).val ∈ (torusChart n).target ∧
      ‖(subgroupLog H x).val‖ < subgroupRadius H hH
    rw [subgroupLog_coe H hH hx]
    exact ⟨(torusChart n).map_source hx.1,hx.2⟩
  map_target' v hv := by
    change torusExp n v.val ∈ (torusChart n).source ∧
      ‖torusChart n (torusExp n v.val)‖ < subgroupRadius H hH
    rw [torusExp_eq_inverse, (torusChart n).right_inv hv.1]
    exact ⟨(torusChart n).map_target hv.1,hv.2⟩
  left_inv' x hx := by
    apply Subtype.ext
    change torusExp n (subgroupLog H x).val = x.val
    rw [subgroupLog_coe H hH hx, torusExp_eq_inverse]
    exact (torusChart n).left_inv hx.1
  right_inv' v hv := by
    apply Subtype.ext
    change (subgroupVectorSpace H).starProjection
      (torusChart n (torusExp n v.val)) = v.val
    rw [torusExp_eq_inverse, (torusChart n).right_inv hv.1]
    exact (subgroupVectorSpace H).starProjection_mem_subspace_eq_self v
  open_source := by
    exact ((torusChart n).isOpen_inter_preimage (isOpen_lt continuous_norm continuous_const)).preimage
      continuous_subtypeVal
  open_target := by
    exact ((torusChart n).open_target.inter
      (isOpen_lt continuous_norm continuous_const)).preimage continuous_subtypeVal
  continuousOn_toFun := by
    exact (subgroupVectorSpace H).orthogonalProjectionOnto.continuous.comp_continuousOn
      ((torusChart n).continuousOn.comp continuous_subtypeVal.continuousOn (fun _ h => h.1))
  continuousOn_invFun := by
    exact ((torusExp_continuous n).comp continuous_subtypeVal).subtype_mk _ |>.continuousOn

theorem subgroupChart_zero_mem : (0 : H) ∈ (subgroupChart H hH).source := by
  refine ⟨torusChart_zero_mem n, ?_⟩
  change ‖torusChart n (0 : Torus n)‖ < subgroupRadius H hH
  rw [torusChart_zero,norm_zero]
  exact subgroupRadius_pos H hH

theorem subgroupChart_zero : subgroupChart H hH 0 = 0 := by
  change (subgroupVectorSpace H).orthogonalProjectionOnto (torusChart n 0) = 0
  rw [torusChart_zero,map_zero]

theorem subgroupChart_add {a b : H} (ha : a ∈ (subgroupChart H hH).source)
    (hb : b ∈ (subgroupChart H hH).source) (hab : a+b ∈ (subgroupChart H hH).source) :
    subgroupChart H hH (a+b) = subgroupChart H hH a + subgroupChart H hH b := by
  change (subgroupVectorSpace H).orthogonalProjectionOnto (torusChart n (a.val+b.val)) = _
  rw [torusChart_add ha.1 hb.1 hab.1,map_add]
  rfl

theorem subgroupChart_distance {a b : H} (ha : a ∈ (subgroupChart H hH).source)
    (hb : b ∈ (subgroupChart H hH).source) :
    dist a b = ‖subgroupChart H hH a - subgroupChart H hH b‖ := by
  change dist a.val b.val = ‖(subgroupLog H a).val - (subgroupLog H b).val‖
  rw [subgroupLog_coe H hH ha,subgroupLog_coe H hH hb]
  exact torusChart_distance ha.1 hb.1

def subgroupEuclideanChart : OpenPartialHomeomorph H
    (EuclideanSpace ℝ (Fin (Module.finrank ℝ (subgroupVectorSpace H)))) :=
  (subgroupChart H hH).trans
    (stdOrthonormalBasis ℝ (subgroupVectorSpace H)).repr.toHomeomorph.toOpenPartialHomeomorph

theorem subgroupEuclideanChart_source :
    (subgroupEuclideanChart H hH).source = (subgroupChart H hH).source := by
  ext x
  simp [subgroupEuclideanChart]

theorem subgroupEuclideanChart_zero_mem : (0 : H) ∈ (subgroupEuclideanChart H hH).source := by
  rw [subgroupEuclideanChart_source]
  exact subgroupChart_zero_mem H hH

theorem subgroupEuclideanChart_zero : subgroupEuclideanChart H hH 0 = 0 := by
  change (stdOrthonormalBasis ℝ (subgroupVectorSpace H)).repr (subgroupChart H hH 0) = 0
  rw [subgroupChart_zero,map_zero]

theorem subgroupEuclideanChart_add {a b : H}
    (ha : a ∈ (subgroupEuclideanChart H hH).source)
    (hb : b ∈ (subgroupEuclideanChart H hH).source)
    (hab : a+b ∈ (subgroupEuclideanChart H hH).source) :
    subgroupEuclideanChart H hH (a+b) =
      subgroupEuclideanChart H hH a + subgroupEuclideanChart H hH b := by
  rw [subgroupEuclideanChart_source] at ha hb hab
  change (stdOrthonormalBasis ℝ (subgroupVectorSpace H)).repr (subgroupChart H hH (a+b)) = _
  rw [subgroupChart_add H hH ha hb hab,map_add]
  rfl

theorem subgroupEuclideanChart_distance {a b : H}
    (ha : a ∈ (subgroupEuclideanChart H hH).source)
    (hb : b ∈ (subgroupEuclideanChart H hH).source) :
    dist a b = ‖subgroupEuclideanChart H hH a - subgroupEuclideanChart H hH b‖ := by
  rw [subgroupEuclideanChart_source] at ha hb
  change dist a b = ‖(stdOrthonormalBasis ℝ (subgroupVectorSpace H)).repr
    (subgroupChart H hH a) - (stdOrthonormalBasis ℝ (subgroupVectorSpace H)).repr
    (subgroupChart H hH b)‖
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact subgroupChart_distance H hH ha hb

end
end Ueda.FlatTorus
