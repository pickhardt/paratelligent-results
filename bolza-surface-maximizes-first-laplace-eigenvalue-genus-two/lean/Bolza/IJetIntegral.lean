import HJets
import HBracketPair
import IJetShift

/-! # From the bracket pairing to moments of ordinary disk derivatives

The unit frame jet of order r includes a factor 2⁻ʳ. Restoring the
ordinary derivatives multiplies every term in a bracket of order n
by 2ⁿ, so its pairing gains a factor 2²ⁿ. The proof exchanges the
finite sums with the integral only after establishing integrability
of each mixed product. -/
namespace Bolza.Crossing.Moment
open MeasureTheory Finset Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (P : JetPair μ)

def V (a : Fin 2) (i : ℕ) (x : X) : ℂ := (2:ℂ)^i * P.u a i x

def mixed (a b c d : Fin 2) (i j k l : ℕ) (x : X) : ℝ :=
  ((V P a i x * V P b j x) * star (V P c k x * V P d l x)).re

def table (a b c d : Fin 2) : Table :=
  fun i j k l => ∫ x, mixed P a b c d i j k l x ∂μ

def Bounded : Prop := ∀ a i, MemLp (P.u a i) ⊤ μ

theorem v_mem (h : Bounded P) (a : Fin 2) (i : ℕ) : MemLp (V P a i) ⊤ μ :=
  (h a i).const_mul _

theorem mixed_integrable [IsFiniteMeasure μ] (h : Bounded P)
    (a b c d : Fin 2) (i j k l : ℕ) : Integrable (mixed P a b c d i j k l) μ := by
  let f (x : X) := V P a i x * V P b j x
  let g (x : X) := V P c k x * V P d l x
  have hf : MemLp f ⊤ μ := (v_mem P h b j).mul' (v_mem P h a i)
  have hg : MemLp g ⊤ μ := (v_mem P h d l).mul' (v_mem P h c k)
  have u : MemLp (fun x => ‖f x‖ * ‖g x‖) ⊤ μ := hg.norm.mul' hf.norm
  have m : AEStronglyMeasurable (mixed P a b c d i j k l) μ := by
    have t : Continuous (fun z : ℂ × ℂ => (z.1 * star z.2).re) := by fun_prop
    exact t.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (u.mono' m ?_).integrable le_top
  filter_upwards with x
  change ‖(f x * star (g x)).re‖ ≤ ‖f x‖ * ‖g x‖
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_star])

private theorem scale (n : ℕ) (a b : Fin 2) (x : X) :
    (((2:ℝ)^n : ℝ) : ℂ) * B n P.u a b x =
      ∑ i ∈ range (n+1), (coef n i : ℂ) * (V P a i x * V P b (n-i) x) := by
  rw [B, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e : (2:ℂ)^n = (2:ℂ)^i * 2^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold coef bin V
  push_cast
  rw [e]
  ring

private theorem sum_pair (n : ℕ) (f g : ℕ → ℂ) :
    ((∑ i ∈ range (n+1), (coef n i : ℂ) * f i) *
      star (∑ j ∈ range (n+1), (coef n j : ℂ) * g j)).re =
    ∑ i ∈ range (n+1), coef n i * ∑ j ∈ range (n+1), coef n j * (f i * star (g j)).re := by
  rw [star_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul',show star (coef n j : ℂ) = (coef n j : ℂ) from Complex.conj_ofReal _,
    mul_assoc,mul_left_comm (f i),Complex.re_ofReal_mul,Complex.re_ofReal_mul]

private theorem expand (n : ℕ) (a b c d : Fin 2) (x : X) :
    ((2:ℝ)^n)^2 * (B n P.u a b x * star (B n P.u c d x)).re =
    ∑ i ∈ range (n+1), coef n i *
      ∑ j ∈ range (n+1), coef n j * mixed P a b c d i (n-i) j (n-j) x := by
  have h := sum_pair n (fun i => V P a i x * V P b (n-i) x)
    (fun j => V P c j x * V P d (n-j) x)
  rw [← scale P n a b x,← scale P n c d x,star_mul',
    show star (((2:ℝ)^n : ℝ) : ℂ) = (((2:ℝ)^n : ℝ) : ℂ) from Complex.conj_ofReal _,
    mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul,← sq] at h
  exact h

private theorem integrate_sum (n : ℕ) (f : ℕ → X → ℝ) (h : ∀ i, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ range (n+1), coef n i * f i x ∂μ) =
      ∑ i ∈ range (n+1), coef n i * ∫ x, f i x ∂μ := by
  rw [integral_finset_sum _ (f := fun i x => coef n i * f i x)
    (fun i _ => (h i).const_mul _)]
  simp only [integral_const_mul]

theorem pairing_integral (h : ∀ (a b c d : Fin 2) (i j k l : ℕ),
      Integrable (mixed P a b c d i j k l) μ)
    (n : ℕ) (a b c d : Fin 2) :
    pairing (table P a b c d) n =
      ((2:ℝ)^n)^2 * ∫ x, (B n P.u a b x * star (B n P.u c d x)).re ∂μ := by
  rw [← integral_const_mul]
  simp_rw [expand]
  let f (i j : ℕ) := mixed P a b c d i (n-i) j (n-j)
  have k (i : ℕ) : Integrable (fun x => ∑ j ∈ range (n+1), coef n j * f i j x) μ :=
    integrable_finset_sum _ (f := fun j x => coef n j * f i j x)
      (fun j _ => (h a b c d i (n-i) j (n-j)).const_mul _)
  rw [integrate_sum n _ k]
  refine sum_congr rfl fun i _ => ?_
  rw [integrate_sum n (f i) (fun j => h a b c d i (n-i) j (n-j))]
  rfl

theorem recover [IsFiniteMeasure μ] (h : Bounded P) (hw : ∀ n x, P.w n x = 1)
    (n : ℕ) (a b c d : Fin 2) :
    bracketPair P n a b c d = (factor n / 2^n)^2 * pairing (table P a b c d) n := by
  rw [bracketPair,pairing_integral P (mixed_integrable P h)]
  simp only [hw,one_mul,div_pow,← mul_assoc]
  rw [div_mul_cancel₀ _ (by positivity)]

/-- Raising the first factor in a product against an antiholomorphic
one-form gives the diagonal entries used in the spectral expansion. -/
def raised (a c : Fin 2) (i : ℕ) (x : X) : ℂ :=
  V P a i x * star (P.u c 0 x)

theorem table_raised (a b c d : Fin 2) (i : ℕ) :
    table P a b c d i 0 0 i =
      ∫ x, (raised P a c i x * star (raised P d b i x)).re ∂μ := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [mixed,raised,V,pow_zero,one_mul,star_mul',star_star]
  congr 1
  ring

section Unit
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} (ν : Measure X) [IsFiniteMeasure ν]
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) (a : Fin 2 → OneForm c)

theorem unit_V (i : Fin 2) (j : ℕ) (x : X) :
    V (unitPair ν m a) i j x = repeated (diskForm c (a i).value x) j 0 := by
  change (2:ℂ)^j * (_ / (2:ℂ)^j) = _
  rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]

theorem unit_bound (i : Fin 2) (j : ℕ) :
    ∃ C : ℝ, ∀ x, ‖V (unitPair ν m a) i j x‖ ≤ C := by
  obtain ⟨C,h⟩ := cauchy_uniform _ (a i).hol (a i).uniform j (1/2) (by norm_num) (by norm_num)
  refine ⟨C,fun x => ?_⟩
  rw [unit_V]
  exact h x 0 (Metric.mem_ball_self (by norm_num))

theorem unit_bounded : Bounded (unitPair ν m a) :=
  fun i j => (a i).jet_mem m ν j

theorem unit_measurable (i : Fin 2) (j : ℕ) :
    Measurable ((unitPair ν m a).u i j) := (a i).jet_meas m j

theorem unit_recover (n : ℕ) (i j k l : Fin 2) :
    bracketPair (unitPair ν m a) n i j k l =
      (factor n / 2^n)^2 * pairing (table (unitPair ν m a) i j k l) n :=
  recover _ (unit_bounded ν m a) (fun _ _ => rfl) n i j k l
end Unit

#print axioms mixed_integrable
#print axioms pairing_integral
#print axioms recover
#print axioms table_raised
#print axioms unit_bound
#print axioms unit_recover
end
end Bolza.Crossing.Moment
