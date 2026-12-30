import CNChart

/-! # Gradient pairing in a measurable orthonormal frame
The first factor in the double sum is the full gradient at a surface
point. Unfold the second factor by the normal projection. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}

structure Frame (a : Chart μ ell) where
  nx : X × Fin a.n → ℝ
  ny : X × Fin a.n → ℝ
  vx : ℝ × ℝ → ℝ
  vy : ℝ × ℝ → ℝ
  bx : Control nx
  by' : Control ny
  cx : Control vx
  cy : Control vy
  matchX : ∀ r ∈ Ioc (0:ℝ) R, ∀ t ∈ Ioc (0:ℝ) 1, nx (a.label (r,t)) = vx (r,t)
  matchY : ∀ r ∈ Ioc (0:ℝ) R, ∀ t ∈ Ioc (0:ℝ) 1, ny (a.label (r,t)) = vy (r,t)

namespace Frame
variable {a : Chart μ ell} (b : Frame a)

def dx (g : ℝ → ℝ) := total a.slots (fun p => g (a.dist p) * b.nx p)
def dy (g : ℝ → ℝ) := total a.slots (fun p => g (a.dist p) * b.ny p)
def speed (g : ℝ → ℝ) (z : ℝ × ℝ) := a.lift (b.dx g) z * b.vx z + a.lift (b.dy g) z * b.vy z
def energy (g : ℝ → ℝ) := ∫ x, ((b.dx g x)^2 + (b.dy g x)^2) ∂μ
def expand (g : ℝ → ℝ) (p : X × Fin a.n) :=
  g (a.dist p) * (b.dx g p.1 * b.nx p + b.dy g p.1 * b.ny p)

theorem squares (g : ℝ → ℝ) (x : X) :
    total a.slots (b.expand g) x = (b.dx g x)^2 + (b.dy g x)^2 := by
  calc
    _ = ∑ i ∈ active a.slots x,
        (b.dx g x * (g (a.dist (x,i)) * b.nx (x,i)) +
         b.dy g x * (g (a.dist (x,i)) * b.ny (x,i))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold expand
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,pow_two,pow_two]; rfl

variable {g : ℝ → ℝ}

theorem ctrlX (h : Continuous g) : Control (b.dx g) :=
  total_control a.occupied ((a.controlled h).mul b.bx)

theorem ctrlY (h : Continuous g) : Control (b.dy g) :=
  total_control a.occupied ((a.controlled h).mul b.by')

theorem ctrlSpeed (h : Continuous g) : Control (b.speed g) :=
  ((a.pull (b.ctrlX h)).mul b.cx).add ((a.pull (b.ctrlY h)).mul b.cy)

theorem ctrlExpand (h : Continuous g) : Control (b.expand g) :=
  (a.controlled h).mul ((((b.ctrlX h).comp measurable_fst).mul b.bx).add
    (((b.ctrlY h).comp measurable_fst).mul b.by'))

theorem pairing [IsFiniteMeasure μ] (h : Continuous g) :
    b.energy g = 2 * ell * (∫ r in (0:ℝ)..R, g r * cosh r * average (b.speed g) r) := by
  unfold energy
  simp_rw [← b.squares g]
  rw [transport a.pos a.occupied a.area (b.ctrlExpand h)]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (by norm_num [R] : 0 ≤ R)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [mul_right_comm (g r)]
  congr 1
  unfold average
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.comp_apply,expand,speed,Chart.lift,a.over r hr t ht,
    b.matchX r hr t ht,b.matchY r hr t ht]

end Frame
end Fermi
end
end Klein.Sys
