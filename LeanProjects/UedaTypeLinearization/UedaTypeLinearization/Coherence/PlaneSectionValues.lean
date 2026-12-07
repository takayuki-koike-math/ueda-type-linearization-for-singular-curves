module
public import UedaTypeLinearization.Background.AnalyticFunctionRealization
public import UedaTypeLinearization.Analyticity.PlaneAnalyticity

/-! Point evaluations and analytic realizations of the actual structure sheaf. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false

def sectionValue {D : Opens (ℂ × ℂ)} {U : Opens D} (p : U) :
    Section (E := ℂ × ℂ) D univ U →+* ℂ where
  toFun s := s.val p ⟨mem_univ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem section_ext_value {D : Opens (ℂ × ℂ)} {U : Opens D}
    (s t : Section (E := ℂ × ℂ) D univ U)
    (h : ∀ p : U, sectionValue p s = sectionValue p t) : s = t := by
  apply Subtype.ext
  funext p hp
  exact h p

theorem sectionValue_res {D : Opens (ℂ × ℂ)} {U V : Opens D} (f : V ⟶ U)
    (s : Section (E := ℂ × ℂ) D univ U) (p : V) :
    sectionValue p ((structureSheaf (E := ℂ × ℂ) D).obj.map f.op s) =
      sectionValue ⟨p.val, f.le p.property⟩ s := rfl

theorem functionOfSection_analytic (D : Opens (ℂ × ℂ)) (U : Opens D)
    (s : Section (E := ℂ × ℂ) D univ U) :
    AnalyticOnNhd ℂ (functionOfSection D U s) (ambientOpen D U) :=
  Background.planeHolomorphicAnalytic_proved _ (ambientOpen D U).isOpen _
    (functionOfSection_holomorphic D U s).contDiffOn

def sectionOfAnalytic (D : Opens (ℂ × ℂ)) (U : Opens D) (f : ℂ × ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ambientOpen D U)) : Section (E := ℂ × ℂ) D univ U :=
  sectionOfFunction D U f
    (contMDiffOn_iff_contDiffOn.mpr (hf.contDiffOn (ambientOpen D U).isOpen.uniqueDiffOn))

@[simp] theorem sectionValue_ofAnalytic (D : Opens (ℂ × ℂ)) (U : Opens D)
    (f : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (ambientOpen D U)) (p : U) :
    sectionValue p (sectionOfAnalytic D U f hf) = f p.val := rfl

@[simp] theorem functionOfSection_value (D : Opens (ℂ × ℂ)) (U : Opens D)
    (s : Section (E := ℂ × ℂ) D univ U) (p : U) :
    functionOfSection D U s (p.val : ℂ × ℂ) = sectionValue p s :=
  functionOfSection_at D U s p

end
end Ueda.AnalyticSheaf
