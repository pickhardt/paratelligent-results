import WAreaOrient
import WAreaChart

/-! # The chart extension follows from the quadratic coordinate law

An oriented disk carries one row of the quadratic polynomial table,
multiplied by a fixed unit scalar. Recentring at b multiplies the
Beltrami component by the square of the frame rotation there. The
two-step change of center supplies the same factor throughout the
comparison ball. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Mirrors Tube QCenter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 17000

variable {X : Type} {p : X → ℂ → X} {a : X → ℂ → ℂ}

def PhaseAtlas (p : X → ℂ → X) (a : X → ℂ → ℂ) : Prop :=
  ∀ x z, z ∈ ball (0:ℂ) diskRadius → ∃ s : ℂ, a x z = s^2 ∧
    ∀ y ∈ ball (0:ℂ) 1, p (p x z) (shift z s y) = p x y

theorem PhaseAtlas.exists_of_centered [TopologicalSpace X] (c : Centered p) :
    ∃ a, (∀ x z, ‖a x z‖ = 1) ∧ PhaseAtlas p a := by
  have one (x : X) (z : ℂ) : ∃ s : ℂ, ‖s‖ = 1 ∧ (z ∈ ball (0:ℂ) diskRadius →
      ∀ y ∈ ball (0:ℂ) 1, p (p x z) (shift z s y) = p x y) := by
    by_cases hz : z ∈ ball (0:ℂ) diskRadius
    · obtain ⟨s,hs,eq⟩ := c.move x z (small_ball (ball_subset_closedBall hz))
      exact ⟨s,hs,fun _ => eq⟩
    · exact ⟨1,norm_one,fun h => (hz h).elim⟩
  choose s u eq using one
  exact ⟨fun x z => s x z ^ 2,fun x z => by rw [norm_pow,u,one_pow],
    fun x z hz => ⟨_,rfl,eq x z hz⟩⟩

variable [MeasurableSpace X] {ν : Measure X} {o : X} {f : Frame (Surface.area ν)}

structure DiskColumn (p : X → ℂ → X) (o : X) (f : Frame (Surface.area ν)) where
  disks : OrientedDisks p o f
  row : Fin 6 → Fin 3
  scalar : Fin 6 → ℂ
  unit : ∀ i, ‖scalar i‖ = 1

namespace DiskColumn
variable (d : DiskColumn p o f)

def piece (i : Fin 6) (z : ℂ) :=
  let b := orientDisk (d.disks.reverse i) z
  d.scalar i * (d.disks.phase i b ^ 2 * Cert.beltrami b (d.row i).val)

def polynomial (i : Fin 6) (u : ℂ) :=
  let b := orientDisk (d.disks.reverse i) u
  fun z => star (d.scalar i) * localQ b (d.disks.phase i b) (d.row i).val z

theorem primary (i : Fin 6) {u : ℂ} (hu : ‖u‖^2 ≤ 0.17) :
    LocalPolynomial (d.polynomial i u) ∧ d.piece i u = star (d.polynomial i u 0) := by
  let b := orientDisk (d.disks.reverse i) u
  have hb : ‖b‖^2 ≤ 0.17 := by unfold b; rwa [orientDisk_norm]
  have hz : b ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith only [hb]
  have hr := (d.disks.law i b hz).1
  refine ⟨⟨b,d.disks.phase i b,star (d.scalar i),d.row i,hb,hr,
    (norm_star _).trans (d.unit i),rfl⟩,?_⟩
  change _ = star (star (d.scalar i) * localQ b (d.disks.phase i b) (d.row i).val 0)
  rw [star_mul',star_star,localQ_zero hb hr]
  rfl

theorem extend (sys : PeriodDisk.BolzaSystole p) (ph : PhaseAtlas p a)
    (i : Fin 6) {u : ℂ} (hu : ‖u‖^2 ≤ 0.17) {z : ℂ} (hz : z ∈ ball (0:ℂ) diskRadius)
    {w : ℂ} (hw : ‖w‖^2 < 0.23)
    (eq : diskPoint p o f i w = p (diskPoint p o f i u) z) :
    d.piece i w = express (a (diskPoint p o f i u) z) z (d.polynomial i u z) := by
  let e := d.disks.reverse i
  let b := orientDisk e u
  let r := d.disks.phase i
  let D := fun y => diskPoint p o f i (orientDisk e y)
  have H : Positioned p D r := d.disks.law i
  have E : D b = diskPoint p o f i u := by unfold D b; rw [orient_twice]
  have hb : ‖b‖^2 ≤ 0.17 := by unfold b; rwa [orientDisk_norm]
  have bz : b ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; nlinarith only [hb]
  have hr : ‖r b‖ = 1 := (H b bz).1
  obtain ⟨s,hs,move⟩ := ph (D b) z hz
  have hc := H.change sys hb hz move
  have hloc := H.location hb (ball_subset_closedBall hz)
  rw [← E,hloc] at eq
  have small (t : ℂ) (ht : ‖t‖^2 < 0.23) : t ∈ PeriodDisk.patch := by
    rw [PeriodDisk.patch,mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (ht.le.trans (by norm_num))
  have q : w = orientDisk e (back b (r b) z) := by
    have v := inside hb hr (ball_subset_closedBall hz)
    apply sys.embedded o (small _ hw) (small _ (by rw [orientDisk_norm]; exact v))
    exact Frame.inj_word f (Flag.head i) eq
  have t : orientDisk e w = back b (r b) z := by rw [q,orient_twice]
  change d.scalar i * (r (orientDisk e w)^2 * Cert.beltrami (orientDisk e w) (d.row i).val) =
    express (a (diskPoint p o f i u) z) z (star (d.scalar i) * localQ b (r b) (d.row i).val z)
  rw [t,hc,← E,hs,express,star_mul',star_star,← mul_smul_comm,
    localQ_phase hb hr _ (ball_subset_closedBall hz)]
  ring

#print axioms primary
#print axioms extend
end DiskColumn
end
end Bolza.Quasi.Weight
