import TwentyAxesWord
import TwentyPull
import TwentySmooth

/-! # Separating the base-rectangle identities from the neighbor analysis -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
variable {d : ℕ}

def Registers (code : ℝ → ℝ → Fin d → ℝ) (v : ℂ → Fin d → ℝ) : Prop :=
  ∀ x ∈ Triangle.rect, code x.1 x.2 =
    v (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q x))

def primary (k : Fin 96) (z : Triangle.Plane) :=
  diskSpin (Flag.split k).2 (Triangle.cpx z)

theorem primary_bound (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T) :
    ‖primary k z‖^2 ≤ 0.17 := by
  rw [primary,norm_diskSpin,Triangle.radius]
  exact Triangle.bound17 hz

theorem grid_disk (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T) :
    q.grid.chart k z = q.disk (Flag.split k).1 (primary k z) := by
  have b := primary_bound k hz
  rw [primary,norm_diskSpin] at b
  change q.mirrors.act (Flag.word k) (p q.center (Triangle.cpx z)) = _
  rw [Flag.word,Flag.form,Frame.act_append,
    tail_diskSpin (f:=q.mirrors) q.lift _ (by nlinarith : ‖Triangle.cpx z‖ < 1)]
  rfl

theorem full_triangle : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, z ∈ Triangle.T := by
  rw [← Triangle.image, Triangle.valid.image]
  apply (ae_withDensity_iff Triangle.weight_meas).mpr
  filter_upwards [ae_restrict_mem (Triangle.triangle_meas Triangle.P Triangle.Q)] with z hz
  exact fun _ => hz

def Overlaps (t : Family) (e : Fin d → Fin 6 → Axes) : Prop :=
  ∀ i k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    DiskGlued t ((e i (Flag.split k).1).raw t (primary k z))
      (chart p (q.blend t (e i)) (q.grid.chart k z))

def joined {t : Family} {code : ℝ → ℝ → Fin d → ℝ} {v : ℂ → Fin d → ℝ}
    {M : Mat d} {e : Fin d → Fin 6 → Axes}
    (r : Raw q M code) (square : ∀ i, MemLp (r.val i) 2 (area ν))
    (eq : Registers code v)
    (axes : ∀ i k z, (e i (Flag.split k).1).raw t (diskSpin (Flag.split k).2 z) =
      transform M (Flag.word k) (v z) i)
    (a : q.Overlaps t e) : Join (area ν) p t d := by
  refine ⟨r.val,fun i => q.blend t (e i),square,?_,fun i y _ => q.boundary t (e i) y⟩
  intro i
  apply q.pull r i (fun y x => DiskGlued t x (chart p (q.blend t (e i)) y))
  intro k
  filter_upwards [full_triangle,a i k] with z hz h
  obtain ⟨b,c⟩ := Triangle.chart_unparam hz
  rw [eq _ c,b,← axes]
  exact h

#print axioms grid_disk
#print axioms joined
end
end Bolza.Quasi.Surface.Layout
