import RSeparation

/-! The squared half trace controls displacement at every center.
Pairing a disk vector with its translate gives the numerator of
hyperbolic distance. Its real part, after a phase adjustment, is the
trace times the original disk norm. No choice of square root is needed. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Motion
variable (f : Motion)

/-- Square of half the trace of either lift to SU(1,1). -/
def halfTraceSq := (1+f.phase.re)/(2*(1-‖f.origin‖^2))

private theorem phase_norm : ‖1+f.phase‖^2 = 2*(1+f.phase.re) := by
  have e : ((‖1+f.phase‖^2:ℝ):ℂ) = 1 + f.phase + conj f.phase + 1 := by
    rw [←mulbar,map_add,map_one]
    linear_combination f.unit_prod
  have u := congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.add_re,Complex.one_re,Complex.conj_re] at u
  linarith only [u]

private theorem pair_norm (x y : ℂ) :
    ‖1 - conj x*y‖^2 = ‖x-y‖^2 + (1-‖x‖^2)*(1-‖y‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    ←mulbar,map_sub,map_mul,map_one,starRingEnd_self_apply]
  ring

private theorem pairing {x : ℂ} (hx : ‖x‖ < 1) :
    (1+f.phase.re)/2 * (1-‖x‖^2)^2 ≤
      ‖f.den x‖^2 * ‖1-conj x*f.atZ x‖^2 := by
  let p := f.den x*(1-conj x*f.atZ x)
  have e : p + f.phase * conj p = (1+f.phase)*((1-‖x‖^2:ℝ):ℂ) := by
    have t : p = f.den x - conj x*(f.origin+f.phase*x) := by
      unfold p
      rw [mul_sub,mul_one,mul_left_comm _ (conj x),f.mul_at hx]
    rw [t,Complex.ofReal_sub,Complex.ofReal_one,←mulbar]
    simp only [den,map_add,map_one,map_sub,map_mul,starRingEnd_self_apply]
    linear_combination (f.origin*conj x-x*conj x) * f.unit_prod
  have u := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p (f.phase*conj p)) 2
  have pos : 0 < 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,mul_pow,f.phase_norm,
    norm_mul f.phase,f.unit,one_mul,Complex.norm_conj] at u
  rw [←mul_pow,←norm_mul]
  change _ ≤ ‖p‖^2
  linarith only [u]

theorem trace_displacement {x : ℂ} (hx : ‖x‖ < 1) :
    (f.halfTraceSq-1)*((1-‖x‖^2)*(1-‖f.atZ x‖^2)) ≤ ‖x-f.atZ x‖^2 := by
  have d := pow_pos (norm_pos_iff.mpr (f.den_ne hx)) 2
  have p := f.gap
  rw [sub_mul,one_mul,sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ d
  rw [←pair_norm]
  refine le_trans (le_of_eq ?_) (f.pairing hx)
  rw [f.boundaryScale hx,halfTraceSq,scaleAt]
  field_simp
  ring

end Motion

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

def TraceBound : Prop :=
  ∀ f ∈ r.cover.deck, (f.origin ≠ 0 ∨ f.phase ≠ 1) → (131:ℝ)/10 ≤ f.halfTraceSq

theorem separated_of_trace (h : r.TraceBound) : r.Separated := by
  rintro x y hx hy ⟨f,hf,rfl⟩ ne
  have hn : f.origin ≠ 0 ∨ f.phase ≠ 1 := by
    by_contra! e
    exact ne (by simp [Motion.atZ,e.1,e.2])
  have a : 0 ≤ 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
  have b : 0 ≤ 1-‖f.atZ x‖^2 := by nlinarith only [hy,norm_nonneg (f.atZ x)]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [h f hf hn]) (mul_nonneg a b))
    (f.trace_displacement hx)

#print axioms separated_of_trace
end Layout
end
end Klein.Stability.Tiles.Triangulation
