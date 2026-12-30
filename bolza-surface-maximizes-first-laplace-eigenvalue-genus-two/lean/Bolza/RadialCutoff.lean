import RadialTile

/-! Pointwise estimate for a partition of unity on three overlapping
charts. The geometric input uses the chain and quotient rules. This
file checks the resulting scalar majorant, including the quintic. -/
namespace Bolza.Radial
noncomputable section
set_option maxHeartbeats 2000000

def quintic (t : ℝ) := (1-t)^3 * (1+3*t+6*t^2)
def d1 (t : ℝ) := -30*t^2*(1-t)^2
def d2 (t : ℝ) := -60*t*(1-t)*(1-2*t)

theorem quintic_eq (t : ℝ) : quintic t = 1-10*t^3+15*t^4-6*t^5 := by
  unfold quintic; ring

theorem quintic_deriv (t : ℝ) : HasDerivAt quintic (d1 t) t := by
  unfold quintic d1
  convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).pow 3).mul
    (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id' t).const_mul 3)).add
      ((hasDerivAt_pow 2 t).const_mul 6)) using 1
  simp; ring

theorem d1_deriv (t : ℝ) : HasDerivAt d1 (d2 t) t := by
  unfold d1 d2
  convert ((hasDerivAt_pow 2 t).const_mul (-30)).mul
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).pow 2) using 1
  simp; ring

theorem d1_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |d1 t| ≤ 1.875 := by
  have h : 0 ≤ t*(1-t) := mul_nonneg ht (by linarith)
  have u : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (2*t-1)]
  unfold d1
  rw [abs_of_nonpos (by have := sq_nonneg (1-t); apply mul_nonpos_of_nonpos_of_nonneg <;> nlinarith)]
  linarith [pow_le_pow_left₀ h u 2]

theorem d2_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |d2 t| ≤ 6 := by
  let x := (1-2*t)^2
  have u : x ≤ 1 := by unfold x; nlinarith
  have v : 0 ≤ (4-3*x)*(1-3*x)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e : d2 t ^ 2 = 225*x*(1-x)^2 := by unfold x d2; ring
  have b : d2 t ^ 2 ≤ 36 := by rw [e]; nlinarith only [v]
  nlinarith [sq_abs (d2 t)]

def param (z : ℂ) : ℝ := max 0 ((‖z‖^2 - 0.17) / 0.06)
def weight (z : ℂ) := quintic (param z)
def rawG (z : ℂ) := |d1 (param z)| * 0.48 / 0.06
def rawL (z : ℂ) := |d2 (param z)| * 0.48^2 / 0.06^2 + |d1 (param z)| / 0.06

theorem raw (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    0 ≤ weight z ∧ rawG z ≤ 16 ∧ rawL z ≤ 420 := by
  have a : 0 ≤ param z := le_max_left _ _
  have b : param z ≤ 1 := max_le (by norm_num) (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have h := d1_bound _ a b
  have h' := d2_bound _ a b
  refine ⟨?_,?_,?_⟩
  · unfold weight quintic
    have : 0 ≤ 1 - param z := by linarith
    positivity
  · unfold rawG; rw [div_le_iff₀ (by norm_num)]; linarith
  · unfold rawL; rw [div_add_div _ _ (by norm_num) (by norm_num),div_le_iff₀ (by norm_num)]; linarith

/-- p is the central chart with cutoff one. An absent neighbour is
represented by a boundary point with cutoff and derivatives zero. -/
structure Chart where
  p : ℂ
  q : ℂ
  r : ℂ
  hp : ‖p‖^2 ≤ 0.17
  hq : ‖q‖^2 ≤ 0.23
  hr : ‖r‖^2 ≤ 0.23

namespace Chart
variable (c : Chart)
def total := weight c.q + weight c.r
def inv := (1+c.total)⁻¹
def factor := 1 + c.total*c.inv
def grad := (rawG c.q + rawG c.r)*c.inv
def lapCost := c.factor*((rawL c.q + rawL c.r)*c.inv + 2*c.grad^2)
def gradCost := c.factor*c.grad

theorem costs : 0 ≤ c.lapCost ∧ c.lapCost ≤ 10000 ∧ 0 ≤ c.gradCost ∧ c.gradCost ≤ 100 := by
  obtain ⟨q,qg,ql⟩ := raw _ c.hq
  obtain ⟨r,rg,rl⟩ := raw _ c.hr
  have p : 0 ≤ c.total := add_nonneg q r
  have i : 0 ≤ c.inv := by unfold inv; positivity
  have j : c.inv ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+c.total)
  have fp : 0 ≤ c.factor := by unfold factor; positivity
  have f : c.factor ≤ 2 := by
    have u : c.total*c.inv ≤ 1 := by
      unfold inv; rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]; linarith
    unfold factor; linarith
  have gp : 0 ≤ c.grad := by unfold grad rawG; positivity
  have g : c.grad ≤ 32 := by
    exact (mul_le_mul (show rawG c.q + rawG c.r ≤ 32 by linarith) j i (by norm_num)).trans
      (by norm_num)
  have lp : 0 ≤ rawL c.q + rawL c.r := by unfold rawL; positivity
  refine ⟨?_,?_,?_,?_⟩
  · unfold lapCost; positivity
  · unfold lapCost
    calc
      _ ≤ (2:ℝ)*(840*1 + 2*32^2) := by
        have : rawL c.q + rawL c.r ≤ 840 := by linarith
        gcongr
      _ ≤ 10000 := by norm_num
  · exact mul_nonneg fp gp
  · exact (mul_le_mul f g gp (by norm_num)).trans (by norm_num)

end Chart
end
end Bolza.Radial
