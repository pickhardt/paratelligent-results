import EighteenTrial

/-! # Averaging three tests without target orthogonality -/
namespace Bolza.Deformation
open MeasureTheory Real
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def avg (v : Fin 3 → ℝ) := (v 0 + v 1 + v 2)/3

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {p : X → ℂ → X} {t : ℝ}
abbrev Trio (μ ν : Measure X) (p : X → ℂ → X) := Fin 3 → Test μ ν p

namespace Trio
variable (a : Trio μ ν p)
def M := avg fun i => (a i).M
def E := avg fun i => (a i).E
def N := avg fun i => (a i).N
def mean := Real.sqrt (avg fun i => (a i).mean^2)

theorem mean_sq : (mean a)^2 = avg fun i => (a i).mean^2 := by
  unfold mean avg
  exact Real.sq_sqrt (by positivity)

variable [IsFiniteMeasure μ] [IsProbabilityMeasure ν]

def form (d : Metric μ ν t) (ht : 0 < t) (hT : t ≤ 0.04) {r : ℝ} (h : N a = r) :
    TrialForm (Tube.firstGap ν p) t r where
  M := M a
  E := E a
  c := mean a
  lower := by
    have s (i : Fin 3) : (1-0.287*t^2)*((a i).N+4*π*(a i).mean^2) ≤ (a i).M-4*π*(a i).mean^2 :=
      ((a i).form d ht hT rfl).lower
    rw [← h,mean_sq]
    unfold M N avg
    linarith only [s 0,s 1,s 2]
  upper := by
    have s (i : Fin 3) : (a i).M*(1-0.287*t^2) ≤ (a i).N :=
      ((a i).form d ht hT rfl).upper
    rw [← h]
    unfold M N avg
    linarith only [s 0,s 1,s 2]
  rayleigh := by
    have s (i : Fin 3) : Tube.firstGap ν p*((a i).M-4*π*(a i).mean^2) ≤ (a i).E :=
      ((a i).form d ht hT rfl).rayleigh
    rw [mean_sq]
    unfold M E avg
    linarith only [s 0,s 1,s 2]

#print axioms form
end Trio
end
end Bolza.Deformation
