import IMotionFiber
import FourteenPolarization
import RealHomology

/-! # A single homology reading along a moving lift

All points are first mapped to the same model fiber by the product
trivialization. The given joint continuity then gives a free homotopy.
No choice of a homology basis at intermediate parameters is needed. -/
namespace Bolza.Geo.WideFamily
open PC PC.MarkedCycles PeriodHodge MeasureTheory Set
noncomputable section
attribute [local instance] TwoCharts.Product.fiberSpace
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option maxRecDepth 15000

variable {a : Wide.Parameters} {Y : Wide.Lifts} (h : Wide.Motion a Y)
    (t : TwoCharts.Product (proj a)) (i : Fin 4)

def origin := charts t Quintic.base (axis 0) (base_eq a)
def terminal := charts t (target a) (axis 1) (target_eq a)

theorem axis_bound (u : unitInterval) : ‖(axis u : ℂ)‖ ≤ 1 := by
  change ‖((u:ℝ):ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
  exact u.property.2

def path (Y : Wide.Lifts) (u v : unitInterval) : Zone :=
  (axis u, (circles i).x v, Y i (axis u) v)

def loop (Y : Wide.Lifts) (u v : unitInterval) : t.F :=
  (t.trivialize (affine a (path i Y u v))).2

include h in
theorem path_cont : Continuous (Function.uncurry (path i Y)) := by
  have fc : Continuous (fun w : unitInterval × unitInterval => ((axis w.1 : ℂ), (w.2:ℝ))) :=
    ((continuous_subtype_val.comp axis_continuous).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have yc : Continuous (fun w : unitInterval × unitInterval => Y i (axis w.1) w.2) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    exact (h.joint i (axis w.1) (axis_bound w.1) w.2 w.2.property).comp
      (f := fun z : unitInterval × unitInterval => ((axis z.1 : ℂ), (z.2:ℝ)))
      (x := w) fc.continuousAt
  have xc : Continuous (fun v : unitInterval => (circles i).x v) :=
    continuousOn_iff_continuous_restrict.mp (circles i).x_cont
  exact (axis_continuous.comp continuous_fst).prodMk ((xc.comp continuous_snd).prodMk yc)

include h in
theorem loop_cont : Continuous (Function.uncurry (loop t i Y)) := by
  have e : ∀ w, Function.uncurry (path i Y) w ∈ TwoCharts.points WDisk a.poly :=
    fun w => h.equation i (axis w.1) _ w.2.property
  have hp : Continuous (affine a ∘ Function.uncurry (path i Y)) :=
    (cover a).affine_cont.comp_continuous (path_cont h i) e
  exact continuous_snd.comp (t.trivialize.continuous.comp hp)

include h in
theorem loop_closed (u : unitInterval) : loop t i Y u 1 = loop t i Y u 0 := by
  have p : path i Y u 1 = path i Y u 0 :=
    Prod.ext rfl (Prod.ext (circles i).closedX (h.close i (axis u)))
  rw [loop,loop,p]

include h in
theorem endpoint_regular : RegularLoop (target a).f (circles i).x (Y i 1) where
  diff := (circles i).diff
  smooth := (circles i).smooth
  lift r hr := by
    have hc : ContinuousAt (fun x : ℝ => ((1:ℂ),x)) r :=
      continuousAt_const.prodMk continuousAt_id
    exact ((h.joint i 1 (by simp) r hr).comp (x:=r) hc).continuousWithinAt
  closedX := (circles i).closedX
  closedY := h.close i 1
  onCurve := h.equation i 1
  nonzero := h.avoid i 1 (by simp)

include h in
theorem loop_origin : (origin t).point.symm ∘ loop t i Y 0 =
    Quintic.base.loop (circles i).x (circles i).y := by
  funext v
  apply (origin t).point.injective
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  have hs : (axis 0 : ℂ) = 0 := by simp [axis]
  have hp : path i Y 0 v = (axis 0,param (circles i).x (circles i).y v) := by
    simp only [path,param,hs,h.start]
  rw [loop,hp]
  exact (charts_aff t _ _ (base_eq a) _ ((circles i).equation v v.property)).symm

include h in
theorem loop_terminal : (terminal t).point.symm ∘ loop t i Y 1 =
    (target a).loop (circles i).x (Y i 1) := by
  funext v
  apply (terminal t).point.injective
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  have hs : (axis 1 : ℂ) = 1 := by simp [axis]
  have hp : path i Y 1 v = (axis 1,param (circles i).x (Y i 1) v) := by
    simp only [path,param,hs]
  rw [loop,hp]
  exact (charts_aff t _ _ (target_eq a) _ (h.equation i 1 v v.property)).symm

#print axioms loop_cont
#print axioms endpoint_regular
#print axioms loop_origin
#print axioms loop_terminal
end
end Bolza.Geo.WideFamily
