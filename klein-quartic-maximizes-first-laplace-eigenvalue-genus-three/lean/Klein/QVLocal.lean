import QVAnalytic
import QVRank
import QVLiouville
import QVCompact

/-! Six constant moments and a vanishing seventh moment. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open Finset
namespace CyclicCover

variable (H : Triple → ℂ) (s : ConeSection Cone 2 H) (C : ℝ) (b : Bounded H C)
  (w : ℂ) (hw : w^7=1) (ne : w ≠ 1)

include hw ne in
theorem evaluate (j : Fin 7) {u y z : ℂ} (t : Sheet u y z) :
    moment H w j y z = coefficient H w j u := by
  have r := sheet t.a t.b
  exact moment_same H w hw ne j _ _ _ _ t.first t.last
    (r.e.trans t.e.symm) (r.weighs.trans t.weighs.symm)

include s hw ne in
theorem analytic (j : Fin 7) (u : ℂ) (a : u ≠ 0) (d : u+1 ≠ 0) :
    AnalyticAt ℂ (coefficient H w j) u := by
  have h : AnalyticAt ℂ (fun t => coefficient H w j (u+t)) (u-u) := by
    rw [sub_self]; exact moment_hol H s w hw ne j u a d
  have g : AnalyticAt ℂ (fun t => t-u) u := analyticAt_id.fun_sub analyticAt_const
  have e : (fun t => coefficient H w j (u+t)) ∘ (fun t => t-u) = coefficient H w j := by
    funext x
    simp only [Function.comp_apply,show u+(x-u) = x by ring]
  have v := AnalyticAt.comp (f:=fun t => t-u) (x:=u) h g
  rw [e] at v
  exact v

end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
