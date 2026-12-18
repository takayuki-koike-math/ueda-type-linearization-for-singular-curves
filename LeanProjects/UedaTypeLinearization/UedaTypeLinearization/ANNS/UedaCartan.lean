module
public import Oka.EmbeddedStein
public import Oka.SteinTransport
public import UedaTypeLinearization.Background.CartanBAnalyticExtension

@[expose] public section

/-! Application to the actual sheaf, coherence predicate and background proposition
of the Ueda project. The ANNS library does not depend on the paper supplement. -/

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
noncomputable section
namespace Oka.Stein.UedaBridge
open Ueda.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
local notation "V" => ℂ × ℂ

def eval {D : Opens V} {U : Opens D} (p : U) : Section (E := V) D univ U →+* ℂ where
  toFun s := s.val p ⟨mem_univ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def space (D : Opens V) : Functions D where
  R := structureSheaf (E := V) D
  ev := fun p => eval p
  res := fun _ _ _ => rfl
  ext := by
    intro U s t he
    apply Subtype.ext
    funext p _
    exact he p
  cont := by
    intro U s
    have h := (functionOfSection_holomorphic D U (E := V) s).continuousOn
    have he : (fun p : U => eval p s) =
        (fun p : U => functionOfSection D U (E := V) s p.val) :=
      funext (fun p => (functionOfSection_at D U s p).symm)
    have ht : Continuous (fun p : U => functionOfSection D U (E := V) s p.val) :=
      h.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
        (fun p => ⟨p.val,p.property,rfl⟩)
    exact (show Continuous (fun p : U => eval p s) by rw [he]; exact ht)

theorem model (D : Opens V) : Presentation (space D) (Subtype.val : D → V) where
  embedding := Topology.IsEmbedding.subtypeVal
  analytic p := by
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [D.isOpen.mem_nhds p.property] with z hz
    exact ⟨fun _ => fun _ => rfl,fun _ => ⟨⟨z,hz⟩,rfl⟩⟩
  pull U g hg := ⟨sectionOfFunction D U g
    ((Oka.AnalyticSheaf.holomorphic_iff_analytic (ambientOpen D U).isOpen).mpr (by
      rintro _ ⟨x,hx,rfl⟩; exact hg x hx)),fun _ => rfl⟩
  localRep p U hp a := by
    have ha := (Oka.AnalyticSheaf.holomorphic_iff_analytic (ambientOpen D U).isOpen).mp
      (functionOfSection_holomorphic D U (E := V) a)
    exact ⟨_,ha _ ⟨p,hp,rfl⟩,Filter.Eventually.of_forall fun x hx =>
      (functionOfSection_at D U a ⟨x,hx⟩).symm⟩

theorem hull (D : Opens V) (K : Set D) :
    (space D).hull K = Ueda.AnalyticSheaf.HolomorphicHull D K := by
  ext p
  constructor
  · intro h f hf r hb
    exact h (sectionOfFunction D ⊤ f (by rw [ambientOpen_top]; exact hf)) r hb
  · intro h s r hb
    let f := functionOfSection D ⊤ (E := V) s
    have he (q : D) : f q.val = (space D).val s q := functionOfSection_at D ⊤ s ⟨q,trivial⟩
    rw [← he]
    exact h f (by simpa only [ambientOpen_top] using functionOfSection_holomorphic D ⊤ (E := V) s)
      r (fun q hq => by rw [he]; exact hb q hq)

theorem stein (D : Opens V) (hc : Ueda.AnalyticSheaf.IsStein D) : IsStein (space D) :=
  (model D).stein (fun K hk => by rw [hull]; exact hc.1 K hk)

theorem cartanB : Ueda.Background.CartanTheoremB := by
  intro D hc M hM q hq
  let := D.isOpen.isLocallyClosed.locallyCompactSpace
  exact (stein D hc).transportB (R := structureSheaf (E := V) D) (N := M) rfl hM hq

theorem cartanA (D : Opens V) (hc : Ueda.AnalyticSheaf.IsStein D)
    {M : SheafOfModules.{0} (structureSheaf (E := V) D)}
    (hM : Coherent (structureSheaf (E := V) D) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  let := D.isOpen.isLocallyClosed.locallyCompactSpace
  exact (stein D hc).transportA (R := structureSheaf (E := V) D) (N := M) rfl hM

#print axioms cartanA
#print axioms cartanB
end Oka.Stein.UedaBridge
