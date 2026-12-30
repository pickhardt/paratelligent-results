import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lorentz coordinates on a convex hull of six points. -/
namespace Klein.Hexagonal
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000

structure UnitVector where
  time : ℝ
  x : ℝ
  y : ℝ
  positive : 0 < time
  norm : time^2 - x^2 - y^2 = 1

namespace UnitVector
def base : UnitVector := ⟨1,0,0,by norm_num,by norm_num⟩

def swap (p : UnitVector) : UnitVector :=
  ⟨p.time,p.y,p.x,p.positive,by linarith only [p.norm]⟩

theorem timelike (p : UnitVector) : |p.x| < p.time := by
  apply lt_of_pow_lt_pow_left₀ (n:=2) p.positive.le
  rw [sq_abs]
  linarith only [p.norm,sq_nonneg p.y]

def east (s : ℝ) (p : UnitVector) : UnitVector where
  time := cosh s * p.time + sinh s * p.x
  x := sinh s * p.time + cosh s * p.x
  y := p.y
  positive := by
    have lt : |sinh s| < cosh s := by
      apply lt_of_pow_lt_pow_left₀ (n:=2) (cosh_pos s).le
      rw [sq_abs]
      linarith only [cosh_sq_sub_sinh_sq s]
    have b := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos lt.le p.timelike
      (abs_nonneg p.x) (cosh_pos s)
    rw [← abs_mul] at b
    linarith only [(abs_lt.mp b).1]
  norm := by
    calc
      _ = (cosh s ^ 2 - sinh s ^ 2)*(p.time^2 - p.x^2) - p.y^2 := by ring
      _ = _ := by rw [cosh_sq_sub_sinh_sq,one_mul,p.norm]

def north (s : ℝ) (p : UnitVector) := (east s p.swap).swap

def pair (p q : UnitVector) := p.time*q.time - p.x*q.x - p.y*q.y

theorem self (p : UnitVector) : pair p p = 1 := by
  simpa only [pair,sq] using p.norm

theorem large (p q : UnitVector) : 1 ≤ pair p q := by
  have t : (1+p.x*q.x+p.y*q.y)^2 ≤ (p.time*q.time)^2 := by
    rw [mul_pow,show p.time^2 = 1+p.x^2+p.y^2 by linarith only [p.norm],
      show q.time^2 = 1+q.x^2+q.y^2 by linarith only [q.norm]]
    linarith only [sq_nonneg (p.x-q.x),sq_nonneg (p.y-q.y),
      sq_nonneg (p.x*q.y-p.y*q.x)]
  unfold pair
  linarith only [le_of_sq_le_sq t (mul_pos p.positive q.positive).le]

end UnitVector

abbrev Hull := ↥(stdSimplex ℝ (Fin 6))
abbrev Corners := Fin 6 → UnitVector

def gram (v : Corners) (a b : Hull) :=
  ∑ i, a.val i * ∑ j, b.val j * (v i).pair (v j)

theorem gram_ge (v : Corners) (a b : Hull) : 1 ≤ gram v a b := by
  calc
    1 = ∑ i, a.val i * ∑ j, b.val j * 1 := by simp [a.property.2,b.property.2]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (UnitVector.large _ _) (b.property.1 j)) (a.property.1 i)

def invCosh (x : ℝ) := log (x + √(x^2-1))

def chordCost (v : Corners) (a b : Hull) :=
  invCosh (max 1 (gram v a b / (√(gram v a a) * √(gram v b b))))

theorem cost_ge (v : Corners) (a b : Hull) : 0 ≤ chordCost v a b := by
  apply log_nonneg
  exact le_add_of_le_of_nonneg (le_max_left _ _) (sqrt_nonneg _)

theorem cost_diag (v : Corners) (a : Hull) : chordCost v a a = 0 := by
  have p := lt_of_lt_of_le zero_lt_one (gram_ge v a a)
  rw [chordCost,← sq,sq_sqrt p.le,div_self p.ne',max_self]
  norm_num [invCosh]

theorem gram_cont (v : Corners) : Continuous (fun p : Hull × Hull => gram v p.1 p.2) := by
  unfold gram
  refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ (continuous_finset_sum _ fun j _ =>
    Continuous.mul ?_ continuous_const)
  · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)

theorem cost_cont (v : Corners) : Continuous (fun p : Hull × Hull => chordCost v p.1 p.2) := by
  have p (x : Hull) : 0 < √(gram v x x) :=
    sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (gram_ge _ _ _))
  have h := (gram_cont v).div (((gram_cont v).comp (continuous_fst.prodMk continuous_fst)).sqrt.mul
    ((gram_cont v).comp (continuous_snd.prodMk continuous_snd)).sqrt)
    (fun u : Hull × Hull => (mul_pos (p u.1) (p u.2)).ne')
  have k := (continuous_const (y:=(1:ℝ))).max h
  apply (k.add ((k.pow 2).sub continuous_const).sqrt).log
  intro u
  exact (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (sqrt_nonneg _)).ne'

#print axioms cost_cont
end
end Klein.Hexagonal
