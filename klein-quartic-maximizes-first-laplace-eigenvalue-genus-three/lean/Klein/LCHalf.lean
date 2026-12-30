import LCTopology

/-! # A side of an essential lifted polygon

Normalize the deck transformation of the core to the dilation by
exp(length) of the upper half-plane. On a semicircle parametrized by
t, the height is radius/cosh t and the unit Euclidean tangent is
(sech t, -tanh t). Hyperbolic speed is one. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Half
def tangent (s : ℝ) : V := (1/cosh s,-sinh s/cosh s)
def height (R t : ℝ) := R/cosh t

theorem dot_eq (r s : ℝ) :
    dot (tangent r) (tangent s) * (cosh r * cosh s) = 1 + sinh r * sinh s := by
  simp only [dot,tangent]
  field_simp

theorem det_eq (r s : ℝ) :
    det (tangent r) (tangent s) * (cosh r * cosh s) = sinh r - sinh s := by
  simp only [det,tangent]
  field_simp
  ring

structure Vertex where
  incoming : ℝ
  outgoing : ℝ
  angle : ℝ
  lower : 0 ≤ angle
  upper : angle < π
  turn : cos angle = dot (tangent incoming) (tangent outgoing)
  orientation : 0 ≤ det (tangent incoming) (tangent outgoing)

def Vertex.corner (v : Vertex) : Annulus.Corner where
  s := v.outgoing
  r := v.incoming
  order := by
    have h := mul_nonneg v.orientation
      (mul_pos (cosh_pos v.incoming) (cosh_pos v.outgoing)).le
    rw [det_eq,sub_nonneg,sinh_le_sinh] at h
    exact h
  turn := v.angle
  lo := v.lower
  hi := v.upper
  tangent := by rw [v.turn,dot_eq]

variable {n : ℕ} {p h a : ℝ}

structure Chain (n : ℕ) (p h a : ℝ) where
  v : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  radius : Fin n → ℝ
  pos : ∀ i, 0 < radius i
  y : Fin n → ℝ
  above : ∀ i, 0 < y i
  seam : Fin n → ℤ
  laps : ∑ i, seam i = 1
  initial : ∀ i, height (radius i) (v i).outgoing = y i
  final : ∀ i, height (radius i) (v (next i)).incoming = exp (seam i*h) * y (next i)
  perimeter : p = ∑ i, ((v (next i)).incoming - (v i).outgoing)
  turning : a = ∑ i, (v i).angle

namespace Chain
variable (q : Chain n p h a)
theorem perimeter_eq : p = ∑ i, (q.v i).corner.p := by
  apply q.perimeter.trans
  rw [sum_sub_distrib,Equiv.sum_comp q.next (fun i => (q.v i).incoming)]
  simp only [Annulus.Corner.p,Vertex.corner,sum_sub_distrib]

theorem increment (i : Fin n) :
    log (cosh (q.v i).outgoing) - log (cosh (q.v (q.next i)).incoming) =
     (q.seam i:ℝ)*h + (log (q.y (q.next i)) - log (q.y i)) := by
  have u := congrArg log (q.initial i)
  have w := congrArg log (q.final i)
  rw [height,log_div (q.pos _).ne' (cosh_pos _).ne'] at u w
  rw [log_mul (exp_pos _).ne' (q.above _).ne',log_exp] at w
  linarith

theorem shift : h = ∑ i, (q.v i).corner.h := by
  have e := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => q.increment i)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← Int.cast_sum,q.laps,
    Equiv.sum_comp q.next (fun i => log (cosh (q.v i).incoming)),
    Equiv.sum_comp q.next (fun i => log (q.y i)),sub_self,add_zero,Int.cast_one,one_mul] at e
  simp only [Annulus.Corner.h,Vertex.corner,log_div (cosh_pos _).ne' (cosh_pos _).ne',
    sum_sub_distrib,e]
#print axioms shift
end Chain
end Half

end Lifted
end
end Klein.Primitive
