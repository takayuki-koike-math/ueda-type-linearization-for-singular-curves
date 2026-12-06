module
public import UedaTypeLinearization.Background.FlatCocycleMonodromy

/-! A locally constant unitary cocycle on a simply-connected, locally
path-connected space is an actual locally constant coboundary. The
gauge is constructed from a section of its actual covering space. -/
@[expose] public section
open Set Topology Bundle
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Cocycle V)

def Cocycle.sectionValue (s : C(Z, (t.coveringCore V hV hc).TotalSpace)) (i : J)
    (x : V i) : DiscreteCircle := ((t.coveringCore V hV hc).localTriv i (s x.val)).2

theorem Cocycle.sectionValue_continuous
    (s : C(Z, (t.coveringCore V hV hc).TotalSpace))
    (hs : (t.coveringCore V hV hc).proj ∘ s = id) (i : J) :
    Continuous (t.sectionValue V hV hc s i) := by
  let K := t.coveringCore V hV hc
  exact ((K.localTriv i).continuousOn_toFun.comp_continuous
    (s.continuous.comp continuous_subtype_val) (fun x => by
      change K.proj (s x.val) ∈ V i
      rw [show K.proj (s x.val) = x.val from congrFun hs x.val]
      exact x.property)).snd

def Cocycle.sectionGauge (s : C(Z, (t.coveringCore V hV hc).TotalSpace))
    (hs : (t.coveringCore V hV hc).proj ∘ s = id) : Cochain V :=
  fun i => ⟨fun x => (show Circle from t.sectionValue V hV hc s i x),
    by
      have h : IsLocallyConstant (t.sectionValue V hV hc s i) :=
        (IsLocallyConstant.iff_continuous (t.sectionValue V hV hc s i)).mpr
          (t.sectionValue_continuous V hV hc s hs i)
      exact h⟩

theorem Cocycle.sectionValue_formula
    (s : C(Z, (t.coveringCore V hV hc).TotalSpace))
    (hs : (t.coveringCore V hV hc).proj ∘ s = id) (i : J) (x : V i) :
    t.sectionValue V hV hc s i x =
      (show DiscreteCircle from t.val i ((hc x.val).choose)
        ⟨x.val, x.property, (hc x.val).choose_spec⟩) *
      (show DiscreteCircle from (s x.val).snd) := by
  change t.discreteCoord V _ i (s x.val).proj _ = _
  have hp : (s x.val).proj = x.val := congrFun hs x.val
  rw [hp]
  exact t.discreteCoord_on V _ i x.val (hc x.val).choose_spec x.property _

theorem Cocycle.sectionGauge_coboundary
    (s : C(Z, (t.coveringCore V hV hc).TotalSpace))
    (hs : (t.coveringCore V hV hc).proj ∘ s = id) :
    coboundary V (t.sectionGauge V hV hc s hs) = t := by
  apply Subtype.ext
  funext i j
  apply LocallyConstant.ext
  intro x
  change (show Circle from t.sectionValue V hV hc s i ⟨x.val, x.property.1⟩) /
    (show Circle from t.sectionValue V hV hc s j ⟨x.val, x.property.2⟩) = t.val i j x
  rw [t.sectionValue_formula V hV hc s hs, t.sectionValue_formula V hV hc s hs]
  change (t.val i ((hc x.val).choose) _ * (show Circle from (s x.val).snd)) /
    (t.val j ((hc x.val).choose) _ * (show Circle from (s x.val).snd)) = t.val i j x
  apply (div_eq_iff_eq_mul).mpr
  rw [← mul_assoc, t.law V i j ((hc x.val).choose) x.val
    x.property.1 x.property.2 (hc x.val).choose_spec]

include hV hc in
theorem Cocycle.exists_gauge_of_simplyConnected [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] : ∃ u : Cochain V, coboundary V u = t := by
  let x₀ : Z := Classical.arbitrary Z
  obtain ⟨s, hs, _⟩ := (t.coveringCore_isCoveringMap V hV hc).existsUnique_continuousMap_lifts
    (ContinuousMap.id Z) x₀ ⟨x₀, (1 : DiscreteCircle)⟩ rfl
  exact ⟨t.sectionGauge V hV hc s hs.2, t.sectionGauge_coboundary V hV hc s hs.2⟩

include hV hc in
theorem Cocycle.class_eq_one_of_simplyConnected [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] : classOf V t = 1 :=
  (classOf_eq_one_iff V t).mpr (t.exists_gauge_of_simplyConnected V hV hc)

end
end Ueda.Flat
