import PeriodCircle
import PeriodRiseLiftGlobal
import PeriodLayerUniform
import PeriodPathRead
import PeriodRiseColumn
import PeriodGraphSource
import PeriodEngine

/-! Direct transport along four fixed projected circles. The argument
uses the inverse square root expansion at the endpoint itself. There is
no assumption that any function of the parameter is analytic. -/
namespace Bolza.PC
noncomputable section
open MeasureTheory PeriodHodge
set_option maxHeartbeats 2000000

namespace Cycle
variable {γ : Cycle} {a : Parameters}

def DiskLift.measured (l : γ.DiskLift a) (j : ℕ) :=
  ∫ t in Set.Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / l.lift 1 t

theorem DiskLift.sum (l : γ.DiskLift a) (hc : CircleCycle γ) (j : ℕ) :
    HasSum (fun n => halfBin n * γ.integral a j n) (l.measured j) := by
  rw [measured, l.integral (hc.small a) 1 (by norm_num)]
  simp only [one_mul]
  exact integral_halfBin_at (γ.form_cont j 0) (γ.ratio_cont a) (hc.small a)

end Cycle

variable {γ : Fin 4 → Cycle} {a : Parameters}

/-- The coordinates of the actual integrals on the perturbed curve. -/
def measuredMatrix (ind : Cycle.Independent γ) (l : ∀ i, (γ i).DiskLift a) (h j : ℕ) :=
  Cycle.readPeriod γ ind h (fun v => (l v).measured j)

theorem measured_eq (ind : Cycle.Independent γ) (hc : ∀ i, CircleCycle (γ i))
    (l : ∀ i, (γ i).DiskLift a) (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    measuredMatrix ind l h j = a.C h j := by
  have y (v : Fin 4) : HasSum
      (fun n => (halfBin n * (γ v).integral a j n) * (1:ℂ)^n) ((l v).measured j) := by
    simpa only [one_pow,mul_one] using (l v).sum (hc v) j
  have t := Cycle.read_sum γ ind a h j hh y
  simp only [one_pow,mul_one] at t
  exact t.unique (a.checked hh hj).1

theorem measured_bounds (ind : Cycle.Independent γ) (hc : ∀ i, CircleCycle (γ i))
    (l : ∀ i, (γ i).DiskLift a) : Enclosed (measuredMatrix ind l) := by
  intro h j hh hj
  rw [measured_eq ind hc l h j hh hj]
  exact a.enclosed h j hh hj

variable {S : ℝ}

/-- Geometric data at the terminal surface. The forms need only belong
to its holomorphic subspace. Independence and spanning are conclusions. -/
structure Endpoint (m : MonicSource S) (a : Parameters) (L : Plane) where
  circles : ∀ i, CircleCycle (m.cycles i)
  lift : ∀ i, (m.cycles i).DiskLift a
  form : Fin 2 → Cohom
  hol : ∀ j, form j ∈ L
  evaluation : ∀ j v, m.periods (form j) v = (lift v).measured j.val

namespace Endpoint
variable {m : MonicSource S} {L : Plane} (b : Endpoint m a L)

theorem column (j : Fin 2) : m.monic.column a.C j = b.form j := by
  refine m.marking.column_eq _ j (b.form j) ?_
  intro h hh
  have r : m.marking.periods (b.form j) = (fun v => (b.lift v).measured j.val) :=
    funext (b.evaluation j)
  rw [r]
  exact (measured_eq m.marking.independent b.circles b.lift h j.val hh j.isLt).symm

include b in
theorem subspace : m.monic.plane a.C ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [b.column]
  exact b.hol j

include b in
theorem isotropic (h : CupIsotropic L) : CupIsotropic (m.monic.plane a.C) :=
  fun x hx y hy => h x (b.subspace hx) y (b.subspace hy)

variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]

include b in
theorem plane (d : PeriodHodge.Surface H U V W) (hs : 1.42812 ≤ S)
    (hi : CupIsotropic L) (hr : Module.finrank ℂ L = 2) :
    m.monic.plane a.C = L := by
  refine Submodule.eq_of_le_of_finrank_eq b.subspace ?_
  rw [← d.frame.monic_target_plane m.monic a.enclosed hs (b.isotropic hi),d.model.plane_rank,hr]

#print axioms measured_eq
#print axioms measured_bounds
#print axioms column
#print axioms plane
end Endpoint
end
end Bolza.PC
