module
public import UedaTypeLinearization.Oka.KernelSections

/-! A section on an open set gives compatible sections on its open subspace. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite Limits
namespace Ueda.SheafGeneration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable (M : SheafOfModules R)

def sectionOnOpen (U : Opens Y) (s : M.val.obj (op U)) : (onOpen M U).sections :=
  PresheafOfModules.sectionsMk
    (fun V => res M (show AnalyticSheaf.ambientOpen U V.unop ≤ U from
      by rintro y ⟨q, hq, rfl⟩; exact q.property) s)
    (by
      intro V W f
      change res M _ (res M _ s) = res M _ s
      exact res_comp M _ _ s)

theorem sectionOnOpen_val (U : Opens Y) (s : M.val.obj (op U)) (V : Opens U) :
    (sectionOnOpen M U s).val (op V) =
      res M (show AnalyticSheaf.ambientOpen U V ≤ U from
        by rintro y ⟨q, hq, rfl⟩; exact q.property) s := rfl

end
end Ueda.SheafGeneration
