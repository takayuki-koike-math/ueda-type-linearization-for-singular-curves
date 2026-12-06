module
public import UedaTypeLinearization.Background.FiniteTorusEuclideanMetric
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Sequences

/-! Elementary local structure of closed additive subgroups of a finite
dimensional real inner product space. Small subgroup vectors yield a
line by compactness and integer approximation; orthogonal projection
then isolates the non-vector part. No closed-subgroup theorem is assumed. -/
@[expose] public section
open Set Topology Filter
namespace Ueda.FlatTorus
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem floor_mul_error (a r : ℝ) (hr : 0 < r) :
    |(⌊a/r⌋ : ℝ) * r - a| ≤ r := by
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (a/r)) hr.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (a/r)) hr
  rw [div_mul_cancel₀ a hr.ne'] at h1 h2
  rw [add_mul,one_mul] at h2
  apply abs_le.mpr
  constructor <;> linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem closed_subgroup_line_of_small_vectors (G : AddSubgroup E)
    (hG : IsClosed (G : Set E))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ x ∈ G, x ≠ 0 ∧ ‖x‖ < ε) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ a : ℝ, a • v ∈ G := by
  have hex (k : ℕ) := hs (1 / ((k : ℝ)+1)) (by positivity)
  choose x hx hx0 hxb using hex
  have hxp (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (hx0 k)
  let u (k : ℕ) : E := ‖x k‖⁻¹ • x k
  have hu (k : ℕ) : ‖u k‖ = 1 := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (hxp k).ne'
  obtain ⟨v,hv,φ,hφ,huv⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq
    (fun k => by simpa only [Metric.mem_sphere,dist_zero_right] using hu k)
  refine ⟨v, by simpa only [Metric.mem_sphere,dist_zero_right] using hv, ?_⟩
  intro a
  have hr0 : Tendsto (fun k => ‖x (φ k)‖) atTop (𝓝 0) :=
    (squeeze_zero (fun k => norm_nonneg (x k)) (fun k => (hxb k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  let b (k : ℕ) : ℝ := (⌊a / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖
  have hb : Tendsto b atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg (b k-a))
      (fun k => ?_) hr0
    exact floor_mul_error a _ (hxp _)
  have hlim : Tendsto (fun k => b k • u (φ k)) atTop (𝓝 (a • v)) := hb.smul huv
  apply hG.mem_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro k
  have he : b k • u (φ k) = (⌊a / ‖x (φ k)‖⌋ : ℤ) • x (φ k) := by
    simp only [b,u,smul_smul,mul_assoc,mul_inv_cancel₀ (hxp _).ne',mul_one]
    exact Int.cast_smul_eq_zsmul ℝ _ _
  rw [he]
  exact G.zsmul_mem (hx _) _

def vectorPart (G : AddSubgroup E) : Submodule ℝ E where
  carrier := {x | ∀ a : ℝ, a • x ∈ G}
  zero_mem' := by intro a; simpa using G.zero_mem
  add_mem' := by intro x y hx hy a; simpa only [smul_add] using G.add_mem (hx a) (hy a)
  smul_mem' := by intro a x hx b; simpa only [smul_smul] using hx (b*a)

theorem vectorPart_le (G : AddSubgroup E) : (vectorPart G).toAddSubgroup ≤ G := by
  intro x hx
  simpa only [one_smul] using hx 1

theorem closed_subgroup_locally_vector (G : AddSubgroup E) (hG : IsClosed (G : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ‖x‖ < ε → (x ∈ G ↔ x ∈ vectorPart G) := by
  let V := vectorPart G
  let H : AddSubgroup E := G ⊓ Vᗮ.toAddSubgroup
  have hH : IsClosed (H : Set E) := hG.inter (Vᗮ.closed_of_finiteDimensional)
  have hi : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ H, ‖x‖ < ε → x = 0 := by
    by_contra! h
    have hs : ∀ ε : ℝ, 0 < ε → ∃ x ∈ H, x ≠ 0 ∧ ‖x‖ < ε := by
      intro ε hε
      obtain ⟨x,hx,hxn,hx0⟩ := h ε hε
      exact ⟨x,hx,hx0,hxn⟩
    obtain ⟨v,hv,hl⟩ := closed_subgroup_line_of_small_vectors H hH hs
    have hvV : v ∈ V := fun a => (hl a).1
    have hvperp : v ∈ Vᗮ := by
      have hh := (hl 1).2
      change (1 : ℝ) • v ∈ Vᗮ at hh
      simpa only [one_smul] using hh
    have hv0 : v = 0 := by
      have hh : v ∈ V ⊓ Vᗮ := ⟨hvV,hvperp⟩
      rw [V.inf_orthogonal_eq_bot] at hh
      exact hh
    simp only [hv0,norm_zero] at hv
    norm_num at hv
  obtain ⟨ε,hε,hi⟩ := hi
  refine ⟨ε,hε,?_⟩
  intro x hx
  constructor
  · intro hxG
    let y := x - V.starProjection x
    have hyH : y ∈ H := ⟨G.sub_mem hxG
      (vectorPart_le G (V.starProjection_apply_mem x)),
      Submodule.sub_starProjection_mem_orthogonal x⟩
    have hyn : ‖y‖ ≤ ‖x‖ := by
      have he : y = Vᗮ.starProjection x := by
        rw [Submodule.starProjection_orthogonal]
        rfl
      rw [he]
      exact Vᗮ.norm_starProjection_apply_le x
    have hy0 := hi y hyH (hyn.trans_lt hx)
    have he : x = V.starProjection x := sub_eq_zero.mp hy0
    rw [he]
    exact V.starProjection_apply_mem x
  · intro hv
    exact vectorPart_le G hv

end
end Ueda.FlatTorus
