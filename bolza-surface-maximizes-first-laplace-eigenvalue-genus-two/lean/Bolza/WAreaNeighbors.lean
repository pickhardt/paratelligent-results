import WAreaMirror

/-! # The common chart of any intersecting pair of cutoff disks

For distinct centers, changing the two angular frames makes the
transition exactly the circular generator. The transition statement
holds on the whole quotient, so it also identifies the scalar germs.
-/
namespace Bolza.Quasi.Mirrors.Broad
open MeasureTheory Metric Tube PeriodDisk
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Centered p) (sys : BolzaSystole p)
include h c sys

theorem common_mirror (u v : Word) (z w : ℂ)
    (hz : ‖z‖^2 ≤ 0.23) (hw : ‖w‖^2 ≤ 0.23)
    (e : f.act u (p o z) = f.act v (p o w))
    (ne : f.act u o ≠ f.act v o) :
    ∃ k l : Fin 16, circle (diskSpin k z) = diskSpin l w ∧
      ∀ x y : X, f.act u x = f.act v y →
        f.g 2 (f.act (Flag.tail k) x) = f.act (Flag.tail l) y := by
  obtain ⟨t,ht,atCenter,mem⟩ := Frame.across h c u v z w hw e
  have bz : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith only [hz]
  have bt : t ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith only [ht]
  obtain ⟨r,hr,move⟩ := c.move o z bz
  obtain ⟨b,hb,rfl⟩ := (shift_bij bz hr).surjOn bt
  rw [shift,move _ hb] at mem atCenter
  have bn : b ≠ 0 := by
    rintro rfl
    rw [c.center] at atCenter
    exact ne atCenter
  obtain ⟨k,hk⟩ := neighbor_frame h c sys (reach_bound hz hr hb ht) mem bn
  obtain ⟨s,inv⟩ := left_word h c u
  let j := (2 : Letter) :: (Flag.tail k ++ (s ++ v))
  have map (x y : X) (a : f.act u x = f.act v y) :
      f.act j y = f.g 2 (f.act (Flag.tail k) x) := by
    rw [show j = (2 : Letter) :: (Flag.tail k ++ (s ++ v)) from rfl,
      Frame.act,Frame.act_append,Frame.act_append,← a,inv]
  have cb : ‖b‖ < 1 := by simpa [mem_ball] using hb
  have fix : f.act j o = o := by
    rw [map _ _ atCenter,tail_diskSpin h k cb,h.cross _ ((norm_diskSpin k b).trans_lt cb),
      hk,← circle_zero,circle_involution (by norm_num : ‖(0:ℂ)‖ < 1),c.center]
  obtain ⟨l,hl⟩ := stabilizer h c sys fix
  have transition (x y : X) (a : f.act u x = f.act v y) :
      f.g 2 (f.act (Flag.tail k) x) = f.act (Flag.tail l) y := by
    rw [← map x y a]
    obtain ⟨q,hq,rfl⟩ := onto_center c o y
    rw [hl _ hq,tail_diskSpin h l hq]
  refine ⟨k,l,?_,transition⟩
  have h1 : ‖circle (diskSpin k z)‖^2 ≤ 0.23 := by
    rw [mirror_distance hr k z hk]
    exact ht
  have h2 : ‖diskSpin l w‖^2 ≤ 0.23 := by rwa [norm_diskSpin]
  have small (x : ℂ) (a : ‖x‖^2 ≤ 0.23) : x ∈ PeriodDisk.patch := by
    rw [PeriodDisk.patch,mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (a.trans (by norm_num))
  apply sys.embedded o (small _ h1) (small _ h2)
  have b1 : ‖z‖ < 1 := by simpa [mem_ball] using bz
  have b2 : ‖w‖ < 1 := by nlinarith only [hw]
  have eq := transition _ _ e
  rw [tail_diskSpin h k b1,h.cross _ ((norm_diskSpin k z).trans_lt b1),
    tail_diskSpin h l b2] at eq
  exact eq

theorem common_lens (u v : Word) (z w : ℂ)
    (hz : ‖z‖^2 ≤ 0.23) (hw : ‖w‖^2 ≤ 0.23)
    (e : f.act u (p o z) = f.act v (p o w))
    (ne : f.act u o ≠ f.act v o) :
    ∃ (k l : Fin 16) (a : ℂ), ‖a‖ < 1 ∧
      Mirror.mobius a = diskSpin k z ∧ Mirror.mobius (-star a) = diskSpin l w ∧
      ‖Mirror.mobius a‖^2 ≤ 0.23 ∧ ‖Mirror.mobius (-star a)‖^2 ≤ 0.23 := by
  obtain ⟨k,l,eq,_⟩ := common_mirror h c sys u v z w hz hw e ne
  obtain ⟨a,ha,hz',hw'⟩ := midpoint_coord ((norm_diskSpin k z).trans_lt (by nlinarith only [hz]))
  rw [eq] at hw'
  exact ⟨k,l,a,ha,hz',hw',by rwa [hz',norm_diskSpin],by rwa [hw',norm_diskSpin]⟩

#print axioms common_mirror
#print axioms common_lens
end
end Bolza.Quasi.Mirrors.Broad
