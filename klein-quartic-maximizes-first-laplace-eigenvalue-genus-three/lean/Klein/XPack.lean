import XRaw
import XMask

/-! # Packing the physical gradient
Each component is represented by a complex L² class. Summing the eight
coordinate energies gives the sixteen scalar energies, separately for
each bank and each derivative direction. The indicator decomposition
therefore splits the original boundary operator isometrically. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000

variable (c : Coding)

private def entry (w : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) : Lp ℂ 2 ν :=
  (entry_mem c n r w i).toLp _

private theorem entry_eq (w : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) :
    ∀ᵐ p ∂ν, entry c w n i r p = framed c n r w p i :=
  (entry_mem c n r w i).coeFn_toLp

private theorem entry_add (x y : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) :
    entry c (x+y) n i r = entry c x n i r + entry c y n i r := by
  apply Lp.ext
  filter_upwards [entry_eq c (x+y) n i r,Lp.coeFn_add (entry c x n i r) (entry c y n i r),
    entry_eq c x n i r,entry_eq c y n i r] with p e f a b
  rw [e,f,Pi.add_apply,a,b,map_add,Pi.add_apply,PiLp.add_apply]

private theorem entry_smul (a : ℝ) (x : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) :
    entry c (a • x) n i r = a • entry c x n i r := by
  apply Lp.ext
  filter_upwards [entry_eq c (a • x) n i r,Lp.coeFn_smul a (entry c x n i r),
    entry_eq c x n i r] with p e f b
  rw [e,f,Pi.smul_apply,b,map_smul,Pi.smul_apply,PiLp.smul_apply]

def whole : ColumnSpace Bulk →ₗ[ℝ] Bundle where
  toFun x := (WithLp.equiv 2 _).symm fun n => (WithLp.equiv 2 _).symm fun i =>
    (WithLp.equiv 2 _).symm fun r => entry c x n i r
  map_add' x y := by
    refine PiLp.ext fun n => PiLp.ext fun i => PiLp.ext fun r => ?_
    exact entry_add c x y n i r
  map_smul' a x := by
    refine PiLp.ext fun n => PiLp.ext fun i => PiLp.ext fun r => ?_
    exact entry_smul c a x n i r

theorem entry_ae (w : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) :
    ∀ᵐ p ∂ν, whole c w n i r p = framed c n r w p i :=
  entry_eq c w n i r

private theorem entry_energy (w : ColumnSpace Bulk) (n : Bool) (i : Fin 8) (r : Bool) :
    normData ν (fun p => ‖framed c n r w p i‖^2) (‖whole c w n i r‖^2) := by
  have e := entry_ae c w n i r
  have f : (fun p => ⟪whole c w n i r p,whole c w n i r p⟫) =ᵐ[ν]
      fun p => ‖framed c n r w p i‖^2 := by
    filter_upwards [e] with p h
    rw [h,real_inner_self_eq_norm_sq]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr f,?_⟩
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,integral_congr_ae f]

private theorem bank_energy (w : ColumnSpace Bulk) (n r : Bool) :
    (∑ i : Fin 8, ‖whole c w n i r‖^2) = ∑ j, ‖rawDeriv c n r (w j)‖^2 := by
  rw [←(framed_norm c n r w).2]
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [integral_finset_sum _ (f:=fun i p => ‖framed c n r w p i‖^2)
    (fun i _ => (entry_energy c w n i r).1)]
  exact sum_congr rfl fun i _ => (entry_energy c w n i r).2.symm

theorem whole_norm (w : ColumnSpace Bulk) : ‖across c.allD w‖^2 = ‖whole c w‖^2 := by
  have b (n : Bool) : ‖whole c w n‖^2 = ∑ r : Bool, ∑ j, ‖rawDeriv c n r (w j)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => bank_energy c w n r
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [b,Fintype.sum_bool,←sum_add_distrib,across_apply,Coding.allD_norm]
  refine sum_congr rfl fun i _ => ?_
  simp only [rawDeriv,if_true,Bool.false_eq_true,if_false,LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]
  ac_rfl

theorem whole_split (w : ColumnSpace Bulk) : ‖across c.allD w‖^2 =
    ‖keepBlock (whole c w)‖^2 + ‖dropBlock (whole c w)‖^2 :=
  (whole_norm c w).trans (restrict_sq _)

#print axioms entry_ae
#print axioms whole_split
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
