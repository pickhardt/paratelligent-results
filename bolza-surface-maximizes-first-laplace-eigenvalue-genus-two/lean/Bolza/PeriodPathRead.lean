import PeriodPath
import PeriodRiseCoords
import PeriodContinuation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The linear reader for periods commutes with summation on the four
cycles. Its image can therefore be continued as an ordinary scalar function. -/
namespace Bolza.PC.Cycle
open Finset Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
variable (γ : Fin 4 → Cycle) (ind : Independent γ)
  (a : Parameters) (h j : ℕ)

theorem read_integral (n : ℕ) (hh : h < 4) :
    halfBin n * readPeriod γ ind h (fun v => (γ v).integral a j n) =
      a.degree h j n := by
  rw [← (coordinate γ ind).forms.degree a h j n hh,ClassForms.rawDegree]
  congr 1
  let F := fun (p q r : ℕ) (v : Fin 4) =>
    multi n p q r * a.mon p q r * (γ v).period ((j:ℤ)+3*p+2*q) n
  have eq : (fun v => (γ v).integral a j n) = layer F n := by
    funext v
    simp only [integral_eq,layer,sum_apply,F]
  rw [eq]
  simp only [layer,map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  let r := n-p-q
  let k := ((j:ℤ)+3*p+2*q)
  change readPeriod γ ind h ((multi n p q r * a.mon p q r) •
      (fun v => (γ v).period k n : Fin 4 → ℂ)) =
    (multi n p q r * a.mon p q r) * (coordinate γ ind).A k n h
  rw [map_smul,smul_eq_mul,read_coordinate]

theorem read_sum {z : ℂ} {y : Fin 4 → ℂ} (hh : h < 4)
    (hs : ∀ v, HasSum (fun n => (halfBin n * (γ v).integral a j n) * z^n) (y v)) :
    HasSum (fun n => a.degree h j n * z^n) (readPeriod γ ind h y) := by
  let A : ℕ → Fin 4 → ℂ := fun n v => halfBin n * (γ v).integral a j n * z^n
  have t : HasSum A y := by
    rw [HasSum,tendsto_pi_nhds]
    intro v
    simp only [A,sum_apply]
    exact hs v
  refine ((readPeriod γ ind h).toContinuousLinearMap.hasSum t).congr_fun ?_
  intro n
  have eq : A n = (z^n * halfBin n) • (fun v => (γ v).integral a j n) := by
    funext v
    simp only [A,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq,← read_integral γ ind a h j n hh]
  change _ = readPeriod γ ind h _
  rw [map_smul,smul_eq_mul]
  ring

theorem transport {f : ℂ → Fin 4 → ℂ} (hh : h < 4) (hj : j < 2)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : ∀ᶠ z : ℂ in 𝓝 0, ∀ v, HasSum
      (fun n => (halfBin n * (γ v).integral a j n) * z^n) (f z v)) :
    readPeriod γ ind h (f 1) = a.C h j := by
  refine a.from_germ hh hj _ ((readPeriod γ ind h).toContinuousLinearMap.comp_analyticOnNhd hf) ?_
  filter_upwards [hg] with z hz
  exact read_sum γ ind a h j hh hz

#print axioms read_integral
#print axioms transport
end
end Bolza.PC.Cycle
