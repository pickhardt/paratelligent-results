import XSupport
import XCode
/-! Orient the two normal components consistently with the mirror readout.
Tangential components have the same orientation on both banks. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

attribute [local instance] sides_full
def adjust (n : Bool) (s : Wall) : ℝ := if n = true ∧ s ≠ 0 then -1 else 1
theorem adjust_norm (n : Bool) (s : Wall) : ‖adjust n s‖ = 1 := by
  unfold adjust
  split <;> simp

theorem adjust_cont (n : Bool) : Continuous (fun p : Sides => adjust n p.1.1) :=
  continuous_prod_of_discrete_left.mpr (fun e => continuous_const (y := adjust n e.1))

def rawDeriv (c : Coding) (n r : Bool) : Bulk →ₗ[ℝ] EdgeL :=
  (if n then bank r true else tanL r).toLinearMap.comp c.graph.jet

def signedSide (n : Bool) : EdgeL →ₗ[ℝ] Sides → ℝ where
  toFun z p := adjust n p.1.1 * edgeRep z p
  map_add' x y := by funext p; simp [mul_add]
  map_smul' a x := by funext p; simp [mul_left_comm]

def framed (c : Coding) (n r : Bool) :=
  joinFields ((signedSide n).comp (rawDeriv c n r))

theorem signed_norm (n : Bool) (z : EdgeL) :
    normData ν (fun p => signedSide n z p ^ 2) (‖z‖^2) := by
  have e : (fun p => z p ^ 2) =ᵐ[ν] (fun p => signedSide n z p ^ 2) := by
    filter_upwards [edgeRep_ae z] with p h
    change z p ^ 2 = (adjust n p.1.1 * edgeRep z p)^2
    rw [h]
    unfold adjust
    split <;> simp
  exact ⟨(normL2 z).1.congr e,(integral_congr_ae e).symm.trans (normL2 z).2⟩

theorem framed_norm (c : Coding) (n r : Bool) (w : ColumnSpace Bulk) :
    normData ν (fun p => ‖framed c n r w p‖^2) (∑ j, ‖rawDeriv c n r (w j)‖^2) :=
  join_data (fun j => signed_norm n (rawDeriv c n r (w j))) (fun _ => assemble_norm _)

theorem framed_mem (c : Coding) (n r : Bool) (w : ColumnSpace Bulk) :
    MemLp (framed c n r w) 2 ν := by
  have a : AEStronglyMeasurable (framed c n r w) ν := by
    change AEStronglyMeasurable
      (assemble ∘ (fun p j => signedSide n (rawDeriv c n r (w j)) p)) ν
    apply assemble.continuous.comp_aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_iff.mpr
    intro j
    let v := rawDeriv c n r (w j)
    exact ((adjust_cont n).aestronglyMeasurable.mul
      ((Lp.memLp v).aestronglyMeasurable.congr (Filter.EventuallyEq.symm (edgeRep_ae v)))).aemeasurable
  exact (memLp_two_iff_integrable_sq_norm a).mpr (framed_norm c n r w).1

theorem entry_mem (c : Coding) (n r : Bool) (w : ColumnSpace Bulk) (i : Fin 8) :
    MemLp (fun p => framed c n r w p i) 2 ν :=
  (PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) i).comp_memLp' (framed_mem c n r w)

#print axioms framed_norm
#print axioms entry_mem
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
