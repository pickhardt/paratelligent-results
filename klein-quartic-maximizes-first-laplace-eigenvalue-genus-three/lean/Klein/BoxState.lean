import BoxChart

/-! Identify the logarithmic directions with the positive square-root
entries of the original trace product. -/
namespace Klein.Box
open Real Finset
noncomputable section
set_option maxHeartbeats 3000000

def Positive (x : Point) := ∀ i : Fin 12, i.val < 6 → 0 < x i

namespace Link
variable (a : Link) {x : Point}

def cosine (x : Point) :=
  (cosh (x a.i)*cosh (x a.j)+cosh (x a.k)) / (sinh (x a.i)*sinh (x a.j))

def factor (x : Point) := sqrt ((a.cosine x + a.sign)/2)

theorem pair (x : Point) :
    2 * (cosh (a.plusArg x)*cosh (a.minusArg x)) =
      cosh (x a.i)*cosh (x a.j) + a.sign*(sinh (x a.i)*sinh (x a.j)) + cosh (x a.k) := by
  have e : a.plusArg x + a.minusArg x = x a.i + a.sign*x a.j := by
    unfold plusArg minusArg; ring
  have d : a.plusArg x - a.minusArg x = x a.k := by
    unfold plusArg minusArg; ring
  have h : 2 * (cosh (a.plusArg x)*cosh (a.minusArg x)) =
      cosh (x a.i + a.sign*x a.j) + cosh (x a.k) := by
    rw [← e,← d,cosh_add,cosh_sub]
    ring
  rw [h,cosh_add]
  have s : a.sign = 1 ∨ a.sign = -1 := by
    have z : (a.sign-1)*(a.sign+1) = 0 := by linarith [a.sq]
    rcases mul_eq_zero.mp z with u|u
    · left; linarith
    · right; linarith
  rcases s with s|s <;> rw [s] <;> simp

theorem exponential (h : Positive x) : exp (a.value x) = a.factor x := by
  have i := sinh_pos_iff.mpr (h a.i a.hi)
  have j := sinh_pos_iff.mpr (h a.j a.hj)
  have e : exp (a.value x)^2 = (a.cosine x + a.sign)/2 := by
    rw [pow_two,← exp_add,← two_mul]
    unfold value
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [exp_add,exp_add,exp_add,exp_neg,exp_neg,
      exp_log (cosh_pos _),exp_log (cosh_pos _),exp_log i,exp_log j]
    unfold cosine
    field_simp
    linarith only [congrArg (fun z : ℝ => z*(sinh (x a.i)*sinh (x a.j))) (a.pair x)]
  unfold factor
  rw [← e,sqrt_sq (exp_pos _).le]
end Link

theorem Route.product (p : Route) {x : Point} (h : Positive x) :
    exp (p.value x) = exp p.c * exp (dot p.v x) * (p.links.map (fun a => a.factor x)).prod := by
  have k (L : List Link) : exp (L.map (fun a => a.value x)).sum =
      (L.map (fun a => a.factor x)).prod := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,exp_add,a.exponential h,ih]
  unfold value
  rw [exp_add,exp_add,k]

namespace Tetra
def offset (i m j : ℕ) (x : Point) :=
  sign m j / 2 * (x (twist (edge i j)) + shift i j * x (cuff (edge i j)))

theorem state (i m : ℕ) {x : Point} (h : Positive x) :
    exp ((route i m).value x) = 1/2 *
    exp (((List.range (count i)).map (fun j => offset i m j x)).sum) *
    ((List.range (count i)).map (fun j => (link i m j).factor x)).prod := by
  have d (L : List ℕ) : dot (L.map (displacement i m)).sum x =
      (L.map (fun j => offset i m j x)).sum := by
    induction L with
    | nil => simp [dot]
    | cons j L ih =>
      simp only [List.map_cons,List.sum_cons,dot_add,ih]
      unfold displacement offset
      rw [dot_add,dot_basis,dot_basis]
      ring
  rw [(route i m).product h]
  simp only [route,exp_log (show (0:ℝ)<1/2 by norm_num),d,List.map_map,Function.comp_def]
end Tetra

#print axioms Tetra.state
end
end Klein.Box
