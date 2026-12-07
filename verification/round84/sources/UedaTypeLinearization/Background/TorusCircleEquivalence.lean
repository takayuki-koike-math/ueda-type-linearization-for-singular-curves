module
public import UedaTypeLinearization.Background.ClosedTorusEuclideanChart
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The actual topological group identification of an L² quotient torus
with a finite product of U(1). Its metric is transported, not replaced
by the chordal product metric. -/
@[expose] public section
open Set Topology
namespace Ueda.FlatTorus
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ)

def torusCircleEquiv : Multiplicative (Torus n) ≃* (Fin n → Circle) where
  toFun x i := (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 from one_ne_zero)) (x.toAdd.ofLp i)
  invFun z := Multiplicative.ofAdd (WithLp.toLp 2 (fun i =>
    (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 from one_ne_zero)).symm (z i)))
  left_inv x := by
    apply Multiplicative.toAdd.injective
    ext i
    exact (AddCircle.homeomorphCircle one_ne_zero).symm_apply_apply _
  right_inv z := by
    funext i
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _
  map_mul' x y := by
    funext i
    simp only [AddCircle.homeomorphCircle_apply]
    exact AddCircle.toCircle_add _ _

theorem torusCircleEquiv_continuous : Continuous (torusCircleEquiv n) := by
  apply continuous_pi
  intro i
  exact (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

theorem torusCircleEquiv_symm_continuous : Continuous (torusCircleEquiv n).symm := by
  change Continuous (fun z : Fin n → Circle => WithLp.toLp 2
    (fun i => (AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 from one_ne_zero)).symm (z i)))
  apply (PiLp.homeomorph 2 (fun _ : Fin n => UnitAddCircle)).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro i
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp (continuous_apply i)

def torusCircleHomeomorph : Multiplicative (Torus n) ≃ₜ (Fin n → Circle) where
  toEquiv := (torusCircleEquiv n).toEquiv
  continuous_toFun := torusCircleEquiv_continuous n
  continuous_invFun := torusCircleEquiv_symm_continuous n

variable {n} {Q : Type} [Group Q] [TopologicalSpace Q]
  (f : Q →* Multiplicative (Torus n))

def rangeAddSubgroup : AddSubgroup (Torus n) where
  carrier := Set.range (fun q => (f q).toAdd)
  zero_mem' := ⟨1, congrArg Multiplicative.toAdd f.map_one⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b, congrArg Multiplicative.toAdd (f.map_mul a b)⟩
  neg_mem' := by
    rintro x ⟨a,rfl⟩
    exact ⟨a⁻¹, congrArg Multiplicative.toAdd (f.map_inv a)⟩

def rangeEquiv (hf : Function.Injective f) : Q ≃ rangeAddSubgroup f :=
  Equiv.ofBijective (fun q => ⟨(f q).toAdd,⟨q,rfl⟩⟩) ⟨
    (fun a b h => hf (congrArg Subtype.val h)),
    (by rintro ⟨x,a,rfl⟩; exact ⟨a,rfl⟩)⟩

theorem rangeEquiv_one (hf : Function.Injective f) : rangeEquiv f hf 1 = 0 := by
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd f.map_one

theorem rangeEquiv_mul (hf : Function.Injective f) (a b : Q) :
    rangeEquiv f hf (a*b) = rangeEquiv f hf a + rangeEquiv f hf b := by
  apply Subtype.ext
  exact congrArg Multiplicative.toAdd (f.map_mul a b)

def rangeHomeomorph (hf : IsEmbedding f) : Q ≃ₜ rangeAddSubgroup f where
  toEquiv := rangeEquiv f hf.injective
  continuous_toFun := hf.continuous.subtype_mk _
  continuous_invFun := by
    apply hf.continuous_iff.mpr
    change Continuous ((f : Q → Multiplicative (Torus n)) ∘
      (rangeEquiv f hf.injective).symm)
    have he : (f : Q → Multiplicative (Torus n)) ∘ (rangeEquiv f hf.injective).symm =
        (fun x : rangeAddSubgroup f => Multiplicative.ofAdd x.val) := by
      funext x
      exact congrArg Subtype.val ((rangeEquiv f hf.injective).apply_symm_apply x)
    rw [he]
    exact continuous_subtypeVal

end
end Ueda.FlatTorus
