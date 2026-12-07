module
public import UedaTypeLinearization.Normalization.CurveMaximum
public import UedaTypeLinearization.Background.CompactReducedMaximum
public import UedaTypeLinearization.Background.CompactHolomorphicNormRigidity

/-! Compact reduced norm rigidity (the former C10) without C12. The compact
maximum argument uses only the locally path-connected curve topology and the
singular-point maximum principle already proved from convergent discs. -/
@[expose] public section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem locallyConstant_of_local_maximum {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] [LocallyConnectedSpace Y] (F : Y → ℝ) (hF : Continuous F)
    (hlocal : ∀ x, IsLocalMax F x → ∀ᶠ y in 𝓝 x, F y = F x) : IsLocallyConstant F := by
  apply IsLocallyConstant.of_constant_on_preconnected_clopens
  intro U hpc hclo a ha b hb
  obtain ⟨c, hcU, hmax⟩ := hclo.isClosed.isCompact.exists_isMaxOn ⟨a, ha⟩ hF.continuousOn
  let V := U ∩ {y | F y = F c}
  have hVo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hm : IsLocalMax F x := by
      filter_upwards [hclo.isOpen.mem_nhds hx.1] with y hy
      exact (hmax hy).out.trans_eq hx.2.symm
    filter_upwards [hclo.isOpen.mem_nhds hx.1, hlocal x hm] with y hy hye
    exact ⟨hy, hye.trans hx.2⟩
  let W := U ∩ {y | F y = F c}ᶜ
  have hWo : IsOpen W := hclo.isOpen.inter (isClosed_eq hF continuous_const).isOpen_compl
  have hd : Disjoint V W := disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hsub : U ⊆ V ∪ W := fun y hy => (eq_or_ne (F y) (F c)).imp (.intro hy) (.intro hy)
  have hall := hpc.subset_left_of_subset_union hVo hWo hd hsub
    (show (U ∩ V).Nonempty from ⟨c, hcU, hcU, rfl⟩)
  exact (hall hb).2.trans (hall ha).2.symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem curveHolomorphicAt_of_locallyHolomorphic {C V : Set X} (hV : IsOpen V)
    (f : X → ℂ) (hf : LocallyHolomorphicOnSubset 𝓘(ℂ, ℂ × ℂ) (C ∩ V) f)
    (p : C) (hp : p.val ∈ V) : CurveHolomorphicAt C (fun q => f q.val) p := by
  obtain ⟨W, hW, hpW, a, ha, hagree⟩ := hf p.val ⟨p.property, hp⟩
  refine ⟨V ∩ W, hV.inter hW, ⟨hp, hpW⟩, a, ha.mono inter_subset_right, ?_⟩
  intro q hq
  exact (hagree ⟨⟨q.property, hq.1⟩, hq.2⟩).symm

theorem compactReducedNormRigidity_proved : Background.CompactReducedNormRigidity X := by
  classical
  intro C hC hcompact J V hV hcover f hf hnorm
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
  letI := reducedCurve_locallyPathConnectedSpace C hC
  have hex (p : C) : ∃ j, p.val ∈ V j := mem_iUnion.mp (hcover p.property)
  choose index hi using hex
  let F : C → ℝ := fun p => ‖f (index p) p.val‖
  have heq (j : J) (p : C) (hp : p.val ∈ V j) :
      F =ᶠ[𝓝 p] (fun q : C => ‖f j q.val‖) := by
    filter_upwards [((hV j).preimage continuous_subtypeVal).mem_nhds hp] with q hq
    exact hnorm (index q) j q.val ⟨q.property, hi q⟩ ⟨q.property, hq⟩
  have hhol (j : J) (p : C) (hp : p.val ∈ V j) :=
    curveHolomorphicAt_of_locallyHolomorphic (hV j) (f j) (hf j) p hp
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (hhol (index p) p (hi p)).continuousAt.norm.congr_of_eventuallyEq (heq _ p (hi p))
  have hlocal (p : C) (hm : IsLocalMax F p) : ∀ᶠ q in 𝓝 p, F q = F p := by
    have hma : IsLocalMax (norm ∘ (fun q : C => f (index p) q.val)) p := by
      filter_upwards [hm, heq (index p) p (hi p)] with q hq hqe
      change ‖f (index p) q.val‖ ≤ ‖f (index p) p.val‖
      rw [← hqe]
      exact hq
    have hc := (hhol (index p) p (hi p)).local_maximum hC hma
    filter_upwards [heq (index p) p (hi p), hc] with q hqe hqc
    exact hqe.trans ((congrArg norm hqc).trans (heq (index p) p (hi p)).self_of_nhds.symm)
  have hF := locallyConstant_of_local_maximum F hcont hlocal
  have hjconst (j : J) (p : C) (hp : p.val ∈ V j) :
      ∀ᶠ q in 𝓝 p, f j q.val = f j p.val := by
    apply (hhol j p hp).local_maximum hC
    filter_upwards [heq j p hp, hF.eventually_eq p] with q hqe hqc
    change ‖f j q.val‖ ≤ ‖f j p.val‖
    rw [← hqe, hqc, (heq j p hp).self_of_nhds]
  intro j A
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let incl : ↥(C ∩ V j) → C := fun q => ⟨q.val, q.property.1⟩
  have hinc : Continuous incl := continuous_subtypeVal.subtype_mk _
  have hc := (hinc.tendsto p).eventually (hjconst j (incl p) p.property.2)
  filter_upwards [hc] with q hq
  change f j q.val ∈ A
  rw [hq]
  exact hp

end
end Ueda.Normalization
