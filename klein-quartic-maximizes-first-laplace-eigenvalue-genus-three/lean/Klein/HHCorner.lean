import HHAnnulus

/-! # Logarithmic direction coordinates at the annular corners

Take the attracting endpoint to infinity in the upper half-plane.
For a tangent making angle θ with the vertical put t = log tan(θ/2).
The components of its direction are sech t and -tanh t. Thus the
dot product of the two directions gives the displayed cosine formula.
Along an edge t increases by the length and log cosh t changes by
the negative Busemann increment. Regrouping at the vertices gives
the three totals in Circuit.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace Annulus
structure Corner where
  s : ℝ
  r : ℝ
  order : s ≤ r
  turn : ℝ
  lo : 0 ≤ turn
  hi : turn < π
  tangent : cos turn * (cosh r * cosh s) = 1 + sinh r * sinh s

namespace Corner
variable (a : Corner)
def p := a.r - a.s
def h := log (cosh a.s / cosh a.r)

private theorem dbl (x : ℝ) : 2 * cosh (x/2)^2 = 1 + cosh x := by
  have t := cosh_two_mul (x/2)
  rw [show 2*(x/2)=x by ring,sinh_sq] at t
  linarith only [t]

private theorem id (r s : ℝ) : (1+cosh (r+s))*(1+cosh (r-s)) =
    2*(cosh r*cosh s) + cosh r ^ 2 + cosh s ^ 2 := by
  rw [cosh_add,cosh_sub]
  linear_combination -(sinh s)^2 * sinh_sq r - (cosh r^2 - 1) * sinh_sq s

private theorem angle :
    2*cos (a.turn/2)^2*(cosh a.r*cosh a.s) = 1+cosh (a.r+a.s) := by
  have t := cos_two_mul (a.turn/2)
  rw [show 2*(a.turn/2)=a.turn by ring] at t
  rw [cosh_add]
  linear_combination a.tangent - (cosh a.r*cosh a.s)*t

private theorem busemann : 2*cosh a.h*(cosh a.r*cosh a.s) = cosh a.r^2+cosh a.s^2 := by
  rw [h,cosh_eq,exp_neg,exp_log (by positivity)]
  field_simp
  ring

theorem bound : Bound (a.p/2) (a.h/2) (a.turn/2) := by
  have lo : 0 ≤ a.turn/2 := by linarith only [a.lo]
  have hi : a.turn/2 < π/2 := by linarith only [a.hi]
  refine ⟨by unfold p;linarith only [a.order],lo,hi,?_⟩
  have cp : 0 ≤ cos (a.turn/2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [lo,pi_pos],hi.le⟩
  have d : 0 < 4*(cosh a.r*cosh a.s) := by positivity
  have e : cosh (a.h/2)^2 = (cos (a.turn/2) * cosh (a.p/2))^2 := by
    apply mul_left_cancel₀ d.ne'
    unfold p
    linear_combination 2 * (cosh a.r * cosh a.s) * dbl a.h + a.busemann -
      2*cosh ((a.r-a.s)/2)^2 * a.angle - (1+cosh (a.r+a.s)) * dbl (a.r-a.s) -
      id a.r a.s
  exact (le_abs_self _).trans ((sq_le_sq.mp e.le).trans_eq
    (abs_of_nonneg (mul_nonneg cp (cosh_pos _).le)))
end Corner

/-- The perimeter and signed translation totals are the sums of the
corner jumps. Six corners can be grouped into any two blocks of three. -/
inductive Circuit : ℕ → ℝ → ℝ → ℝ → Prop
  | triangle (a b c : Corner) : Circuit 3 (a.p+b.p+c.p) (a.h+b.h+c.h)
      (a.turn+b.turn+c.turn)
  | hexagon {p q h k a b : ℝ} (u : Circuit 3 p h a) (v : Circuit 3 q k b) :
      Circuit 6 (p+q) (h+k) (a+b)

theorem Circuit.bound {n : ℕ} {p h a : ℝ} (c : Circuit n p h a) :
    Bound (p/(2*n)) (h/(2*n)) (a/(2*n)) := by
  induction c with
  | triangle x y z =>
    norm_num
    convert x.bound.third y.bound z.bound using 1 <;> ring
  | hexagon _ _ x y =>
    norm_num at x y ⊢
    convert x.half y using 1 <;> ring

#print axioms Circuit.bound
end Annulus

/-- Only the three- and six-corner circuits of a triple are needed. -/
structure PolygonLaw {l : ℕ → ℝ} (a : Surface l) where
  annulus : ℕ → ℝ → ℝ → ℕ → Prop
  corners : ∀ n p turn i, annulus n p turn i → a.simple i ∧
    Annulus.Circuit n p (l i) turn

theorem PolygonLaw.straighten {l : ℕ → ℝ} {a : Surface l} (D : PolygonLaw a)
    (n : ℕ) (p turn : ℝ) (i : ℕ) (e : D.annulus n p turn i) :
    a.simple i ∧ cosh (l i / (2*n)) ≤ cos (turn / (2*n)) * cosh (p / (2*n)) := by
  obtain ⟨s,c⟩ := D.corners _ _ _ _ e
  exact ⟨s,c.bound.value⟩

#print axioms PolygonLaw.straighten
end
end Klein.Primitive
