module
public import UedaTypeLinearization.Background.FlatCoverLocalGauges

/-! The original quotient topology is preserved when passing to a
simply-connected open cover. This is an actual closed group embedding,
constructed by local gauges and common refinement. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {Z J L : Type} [TopologicalSpace Z] [LocallyConnectedSpace Z]
  (V : J → Set Z) (W : L → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hW : ∀ l, IsOpen (W l))
  (hcV : ∀ x, ∃ j, x ∈ V j) (hcW : ∀ x, ∃ l, x ∈ W l)

include hcV hcW in
theorem commonCover_covers (x : Z) : ∃ a, x ∈ commonCover V W a := by
  obtain ⟨j, hj⟩ := hcV x
  obtain ⟨l, hl⟩ := hcW x
  exact ⟨(l,j), hl, hj⟩

include hV hW hcV hcW in
theorem commonLeft_injective : Function.Injective ((commonLeft V W).pullClass _ _) :=
  Refinement.pullClass_injective _ _ _ (Homeomorph.refl Z) (fun _ => rfl)
    (fun a => (hW a.1).inter (hV a.2)) (commonCover_covers V W hcV hcW)

include hV hW hcV hcW in
theorem commonRight_injective : Function.Injective ((commonRight V W).pullClass _ _) :=
  Refinement.pullClass_injective _ _ _ (Homeomorph.refl Z) (fun _ => rfl)
    (fun a => (hW a.1).inter (hV a.2)) (commonCover_covers V W hcV hcW)

variable (hg : ∀ t : Cocycle V, Nonempty (LocalGauges V W t))

include hV hcV hg in
theorem exists_comparison_class (q : Class V) : ∃ r : Class W,
    (commonRight V W).pullClass _ _ r = (commonLeft V W).pullClass _ _ q := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    let u := (hg t).some
    exact ⟨classOf W (u.transition hcV hV), (u.common_class_eq hcV hV).symm⟩

def compareClass : Class V →* Class W where
  toFun q := (exists_comparison_class V W hV hcV hg q).choose
  map_one' := by
    apply commonRight_injective V W hV hW hcV hcW
    rw [(exists_comparison_class V W hV hcV hg 1).choose_spec, map_one, map_one]
  map_mul' q r := by
    apply commonRight_injective V W hV hW hcV hcW
    rw [(exists_comparison_class V W hV hcV hg (q*r)).choose_spec, map_mul,
      map_mul, (exists_comparison_class V W hV hcV hg q).choose_spec,
      (exists_comparison_class V W hV hcV hg r).choose_spec]

theorem compareClass_equation (q : Class V) :
    (commonRight V W).pullClass _ _ (compareClass V W hV hW hcV hcW hg q) =
      (commonLeft V W).pullClass _ _ q :=
  (exists_comparison_class V W hV hcV hg q).choose_spec

theorem compareClass_injective :
    Function.Injective (compareClass V W hV hW hcV hcW hg) := by
  intro q r h
  apply commonLeft_injective V W hV hW hcV hcW
  rw [← compareClass_equation V W hV hW hcV hcW hg q,
    ← compareClass_equation V W hV hW hcV hcW hg r, h]

theorem compareClass_continuous :
    letI := classTopology V
    letI := classTopology W
    Continuous (compareClass V W hV hW hcV hcW hg) := by
  letI := classTopology V
  letI := classTopology W
  letI := classTopology (commonCover V W)
  have he := (commonRight V W).pullClass_isClosedEmbedding _ _ (Homeomorph.refl Z)
    (fun _ => rfl) hW (fun a => (hW a.1).inter (hV a.2))
    (commonCover_covers V W hcV hcW)
  apply he.isEmbedding.continuous_iff.mpr
  have eqn : ((commonRight V W).pullClass _ _) ∘
      compareClass V W hV hW hcV hcW hg = (commonLeft V W).pullClass _ _ :=
    funext (compareClass_equation V W hV hW hcV hcW hg)
  rw [eqn]
  exact (commonLeft V W).continuous_pullClass _ _

theorem compareClass_isClosedEmbedding :
    letI := classTopology V
    letI := classTopology W
    IsClosedEmbedding (compareClass V W hV hW hcV hcW hg) := by
  letI := classTopology V
  letI := classTopology W
  letI := class_compactSpace V hV
  letI := class_t2Space W hW
  exact (compareClass_continuous V W hV hW hcV hcW hg).isClosedEmbedding
    (compareClass_injective V W hV hW hcV hcW hg)

include hV hW hcV hcW in
theorem simplyConnectedCover_closedEmbedding [LocallyPathConnectedSpace Z]
    (hsc : ∀ l, SimplyConnectedSpace (W l)) :
    ∃ f : Class V →* Class W,
      letI := classTopology V
      letI := classTopology W
      IsClosedEmbedding f := by
  let hg := exists_localGauges_of_simplyConnected V W hcV hV hW hsc
  exact ⟨compareClass V W hV hW hcV hcW hg,
    compareClass_isClosedEmbedding V W hV hW hcV hcW hg⟩
end
end Ueda.Flat
