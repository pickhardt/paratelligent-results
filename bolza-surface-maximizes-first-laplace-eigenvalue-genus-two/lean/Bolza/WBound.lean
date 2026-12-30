import WAtlas
import MomentDensityBase

/-! # Normalized projection as a bounded section

First construct the projected element of L². Its bounded representative
will be obtained from the disk estimate. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Filter Moment
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
abbrev B (μ : Measure X) := Lp ℂ ⊤ μ

def undivide [IsFiniteMeasure μ] (n : ℝ) (w : B μ) : L μ :=
  n • ((Lp.memLp w).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)).toLp _

theorem undivide_ae [IsFiniteMeasure μ] (n : ℝ) (w : B μ) :
    ∀ᵐ x ∂μ, undivide n w x = n • (w x) := by
  have h := (Lp.memLp w).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)
  filter_upwards [Lp.coeFn_smul n (h.toLp _),h.coeFn_toLp] with x e f
  exact e.trans (congrArg (n • ·) f)

theorem mass {v : L μ} {w : X → ℂ} (h : (v : X → ℂ) =ᵐ[μ] w) :
    ‖v‖^2 = ∫ x, ‖w x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x e
  rw [real_inner_self_eq_norm_sq,e]

theorem undivide_norm [IsFiniteMeasure μ] {n : ℝ} (hn : 0.06252 ≤ n) (w : B μ)
    (h : (∫ x, ‖w x‖^2 ∂μ) = 1) : ‖undivide n w‖ = n := by
  have g := (Lp.memLp w).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)
  have e : ‖g.toLp _‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [mass g.coeFn_toLp,h,one_pow]
  rw [undivide,norm_smul,e,mul_one,Real.norm_of_nonneg (by linarith only [hn] : 0 ≤ n)]

def projectUnit (d : Operator μ) (u : L μ) : L μ := ‖d.project u‖⁻¹ • d.project u

theorem unit_mem (d : Operator μ) (u : L μ) : projectUnit d u ∈ d.harmonic :=
  d.harmonic.smul_mem _ (d.project_mem u)

structure Bounded (n : ℝ) (w : B μ) (v : L μ) where
  field : B μ
  rep : (v : X → ℂ) =ᵐ[μ] field
  close : ‖field - w‖ ≤ loss n
  norm : ‖v‖ = 1

variable [TopologicalSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} {a : X → ℂ → ℂ} {d : Operator (A ν)}

def bounded (charts : ∀ x, Disk.Chart ν (p x))
    (inj : ∀ x, Set.InjOn (p x) (Disk.patch 0.41))
    (hu : ∀ x z, ‖a x z‖ = 1) (reg : Regular d p a)
    {n : ℝ} (hn : 0.06252 ≤ n) (w : B (A ν))
    (un : (∫ x, ‖w x‖^2 ∂A ν) = 1) (sup : ‖w‖ ≤ 0.5349)
    (near : Nearby p a (undivide n w)) (f : Blend d (undivide n w)) :
    Bounded n w (projectUnit d (undivide n w)) := by
  let u := undivide n w
  let v := projectUnit d u
  have k : |‖d.project u‖ - n| ≤ budget+δ := by
    have i := (abs_norm_sub_norm_le (d.project u) u).trans (f.to_raw (Surface.area_volume ν))
    rwa [show ‖u‖ = n from undivide_norm hn w un] at i
  have j : ∀ᵐ x ∂A ν, ‖v x - w x‖ ≤ loss n := by
    filter_upwards [disk_error charts inj hu reg near f,undivide_ae n w,sup_bound w sup,
      Lp.coeFn_smul ‖d.project u‖⁻¹ (d.project u)] with x e r c t
    rw [r] at e
    change (v x) = ‖d.project u‖⁻¹ • (d.project u x) at t
    rw [t]
    exact normalize hn k (by linarith only [c]) e
  have ht : MemLp (fun x => v x) ⊤ (A ν) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable v) (loss n + 0.5349) ?_
    filter_upwards [j,sup_bound w sup] with x e l
    linarith only [norm_sub_norm_le (v x) (w x),e,l]
  refine ⟨ht.toLp _,ht.coeFn_toLp.symm,bound_sup _ (loss_nonneg hn) ?_,?_⟩
  · filter_upwards [j,ht.coeFn_toLp,Lp.coeFn_sub (ht.toLp _) w] with x e s r
    rw [r,Pi.sub_apply,s]
    exact e
  · have pos := positive hn k
    change ‖‖d.project u‖⁻¹ • d.project u‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']

#print axioms undivide_norm
#print axioms bounded
end
end Bolza.Quasi.Weight
