import EighteenDensity
import SeventeenRayleigh
import TrialComparison

/-! # The Rayleigh comparison on the marked surface -/
namespace Bolza.Deformation
open MeasureTheory Real
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {t : ℝ} {p : X → ℂ → X}

theorem shift {f : X → ℝ} [IsFiniteMeasure μ] (h : Integrable f μ)
    (h₂ : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    Integrable (fun x => (f x-c)^2) μ ∧
    (∫ x, (f x-c)^2 ∂μ) = (∫ x, f x^2 ∂μ) - 2*c*(∫ x, f x ∂μ) + μ.real Set.univ*c^2 := by
  have eq : (fun x => (f x-c)^2) = fun x => f x^2-2*c*f x+c^2 := by funext x; ring
  have m := h.const_mul (2*c)
  rw [eq]
  refine ⟨(h₂.sub m).add (integrable_const _),?_⟩
  change (∫ x, f x^2 - 2*c*f x + c^2 ∂μ) = _
  have ii : Integrable (fun x => f x^2-2*c*f x) μ := h₂.sub m
  rw [integral_add ii (integrable_const (c^2)),integral_sub h₂ m,
    integral_const_mul,integral_const,smul_eq_mul]

theorem gap_nonneg (ν : Measure X) (p : X → ℂ → X) : 0 ≤ Tube.firstGap ν p := by
  unfold Tube.firstGap
  rcases (Tube.testValues ν (Tube.scaled p)).eq_empty_or_nonempty with e|e
  · rw [e,Real.sInf_empty]
  apply le_csInf e
  rintro _ ⟨f,g,_,_,_,_,v,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) v.le

structure Test (μ ν : Measure X) (p : X → ℂ → X) where
  f : X → ℝ
  g : X → ℂ
  reg : Tube.COne (Tube.scaled p) f g
  orig : Integrable f μ
  orig₂ : Integrable (fun x => f x ^ 2) μ
  mean_zero : (∫ x, f x ∂μ) = 0
  int : Integrable f ν
  int₂ : Integrable (fun x => f x ^ 2) ν
  dir : Integrable (fun x => ‖g x‖^2) ν

namespace Test
variable (a : Test μ ν p)
def N := ∫ x, a.f x^2 ∂μ
def M := 4*π * (∫ x, a.f x^2 ∂ν)
def E := 4*π * (∫ x, ‖a.g x‖^2 ∂ν)
def mean := ∫ x, a.f x ∂ν

variable [IsFiniteMeasure μ] [IsProbabilityMeasure ν]

theorem lower (d : Metric μ ν t) (ht : 0 < t) (hT : t ≤ 0.04) :
    margin t * (a.N+4*π*a.mean^2) ≤ a.M-4*π*a.mean^2 := by
  obtain ⟨i,ib⟩ := shift a.orig a.orig₂ a.mean
  obtain ⟨j,jb⟩ := shift a.int a.int₂ a.mean
  have q := (d.compare ht hT (fun _ => sq_nonneg _) i j).1
  rw [ib,jb,a.mean_zero,d.total,measureReal_univ_eq_one] at q
  unfold M N mean
  unfold mean at q
  linarith only [q]

def form (d : Metric μ ν t) (ht : 0 < t) (hT : t ≤ 0.04) {r : ℝ} (h : a.N = r) :
    TrialForm (Tube.firstGap ν p) t r where
  M := a.M
  E := a.E
  c := a.mean
  lower := by rw [← h]; exact a.lower d ht hT
  upper := by rw [mul_comm]; exact (d.compare ht hT (fun _ => sq_nonneg _) a.orig₂ a.int₂).2.trans_eq h
  rayleigh := by
    have s := Tube.variational (gap_nonneg ν p) le_rfl a.reg a.int a.int₂ a.dir
    unfold M mean E
    linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 4*π)]

#print axioms form
end Test
end
end Bolza.Deformation
