module
public import UedaTypeLinearization.Normalization.FiniteProjection

/-! The implicit-function theorem gives actual local charts on the polynomial
zero locus wherever the vertical derivative is nonzero. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace
open scoped Topology
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

def rootPoint {D : Opens ℂ} {p : ℂ → ℂ[X]}
    (z : RootSpace (fun x : D => p x.val)) : ℂ × ℂ := (z.val.1.val, z.val.2)

theorem continuous_rootPoint (D : Opens ℂ) (p : ℂ → ℂ[X]) :
    Continuous (rootPoint (D := D) (p := p)) :=
  ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val)

def projectionChart (D : Opens ℂ) (p : ℂ → ℂ[X])
    (z : RootSpace (fun x : D => p x.val))
    (V : Set (ℂ × ℂ))
    (Q : Extension.TransverseInverseBranch (fun w => (p w.1).eval w.2) V (rootPoint z)) :
    OpenPartialHomeomorph (RootSpace (fun x : D => p x.val)) D := by
  classical
  let T : Set D := {x | x.val ∈ ball (rootPoint z).1 Q.horizontalRadius}
  let g : D → RootSpace (fun x : D => p x.val) := fun x =>
    if hx : x ∈ T then ⟨(x, Q.Y (x.val, 0)), Q.inverse_equation
      ⟨hx, mem_ball_self Q.transverse_pos⟩⟩ else z
  have hbox (x : D) (hx : x ∈ T) : (x.val, (0 : ℂ)) ∈ Q.targetBox :=
    ⟨hx, mem_ball_self Q.transverse_pos⟩
  have hg (x : D) (hx : x ∈ T) : rootPoint (g x) = Q.chart.symm (x.val, 0) := by
    dsimp only [g]
    rw [dif_pos hx]
    exact Prod.ext (Q.inverse_first_coordinate (hbox x hx)).symm rfl
  refine {
    toFun := rootProjection (fun x : D => p x.val)
    invFun := g
    source := rootPoint ⁻¹' Q.source
    target := T
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := Q.isOpen_source.preimage (continuous_rootPoint D p)
    open_target := isOpen_ball.preimage continuous_subtype_val
    continuousOn_toFun := (continuous_rootProjection _).continuousOn
    continuousOn_invFun := ?_ }
  · intro w hw
    have h := hw.2
    change Q.chart (rootPoint w) ∈ Q.targetBox at h
    rw [Q.chart_eq] at h
    exact h.1
  · intro x hx
    change rootPoint (g x) ∈ Q.source
    rw [hg x hx]
    exact Q.inverse_mem_source (hbox x hx)
  · intro w hw
    have hx : rootProjection (fun x : D => p x.val) w ∈ T := by
      have h := hw.2
      change Q.chart (rootPoint w) ∈ Q.targetBox at h
      rw [Q.chart_eq] at h
      exact h.1
    change w.val.1 ∈ T at hx
    apply Subtype.ext
    apply Prod.ext
    · simp only [g, dif_pos hx, rootProjection]
    · have he : Q.chart (rootPoint w) = (w.val.1.val, 0) := by
        rw [Q.chart_eq]
        exact Prod.ext rfl w.property
      have hi := Q.chart.left_inv hw.1
      rw [he] at hi
      simpa only [g, dif_pos hx, rootProjection, Extension.TransverseInverseBranch.Y,
        rootPoint] using congrArg Prod.snd hi
  · intro x hx
    simp only [g, dif_pos hx, rootProjection]
  · have hinv : ContinuousOn (fun x : D => Q.Y (x.val, 0)) T := by
      apply Q.analyticOnNhd_Y.continuousOn.comp
        (continuous_subtype_val.prodMk continuous_const).continuousOn
      exact hbox
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.mpr
    apply (continuous_subtype_val.prodMk
      (continuousOn_iff_continuous_restrict.mp hinv)).congr
    intro x
    change (x.val, Q.Y (x.val.val, 0)) = (g x.val).val
    simp only [g, dif_pos x.property]

theorem projectionChart_center (D : Opens ℂ) (p : ℂ → ℂ[X])
    (z : RootSpace (fun x : D => p x.val)) (V : Set (ℂ × ℂ))
    (Q : Extension.TransverseInverseBranch (fun w => (p w.1).eval w.2) V (rootPoint z)) :
    z ∈ (projectionChart D p z V Q).source := Q.center_mem_source

theorem rootProjection_localHomeomorphAt (D : Opens ℂ) (p : ℂ → ℂ[X])
    (z : RootSpace (fun x : D => p x.val))
    (ha : AnalyticAt ℂ (fun w : ℂ × ℂ => (p w.1).eval w.2) (rootPoint z))
    (hd : deriv (fun y => (p z.val.1.val).eval y) z.val.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (RootSpace (fun x : D => p x.val)) D,
      z ∈ e.source ∧ (e : _ → _) = rootProjection (fun x : D => p x.val) := by
  obtain ⟨Q⟩ := Extension.exists_transverseInverseBranch
    (fun w : ℂ × ℂ => (p w.1).eval w.2) univ isOpen_univ (rootPoint z)
    (mem_univ _) ha z.property hd
  exact ⟨projectionChart D p z univ Q, projectionChart_center D p z univ Q, rfl⟩

end
end Ueda.Normalization
