import RegAngle
import MirrorQuadratic

/-! # Symbolic polynomials for the three holomorphic quadratic coefficients

Each block advances the exponent by eight. The second component is
−i times a difference, so its real part is the difference of imaginary
parts and its imaginary part is the reversed difference of real parts. -/
namespace Bolza.Cert
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

def qblock : ℕ → List ℤ → Poly × Poly
  | _, [] => (const 0, const 0)
  | m, a::t =>
    let c := const ((a:ℚ) / (10^27:ℕ))
    let v := powerPair m
    let u := qblock (m+8) t
    (add (mul c v.1) u.1, add (mul c v.2) u.2)

def qpoly (i : ℕ) : Poly × Poly :=
  let a := qblock 0 Mirror.Q.qa
  let b := qblock 4 Mirror.Q.qb
  if i = 0 then (add a.1 b.1, add a.2 b.2)
  else if i = 1 then (add a.2 (neg b.2), add b.1 (neg a.1))
  else qblock 2 Mirror.Q.qc

theorem val_qblock (z : ℂ) (s : ℝ) (m : ℕ) (t : List ℤ) :
    val z.re z.im s (qblock m t).1 = (Mirror.Q.block (fun n => z^n) m t).re ∧
    val z.re z.im s (qblock m t).2 = (Mirror.Q.block (fun n => z^n) m t).im := by
  induction t generalizing m with
  | nil => simp [qblock,Mirror.Q.block]
  | cons a t ih =>
    obtain ⟨r,j⟩ := val_powerPair z s m
    obtain ⟨hr,hj⟩ := ih (m+8)
    simp only [qblock,Mirror.Q.block,val_add,val_mul,val_const,r,j,hr,hj,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,sub_zero,Mirror.Q.decimal]
    exact ⟨True.intro,True.intro⟩

theorem val_qpoly (z : ℂ) (s : ℝ) (i : ℕ) :
    val z.re z.im s (qpoly i).1 = (Mirror.Q.component (fun n => z^n) i).re ∧
    val z.re z.im s (qpoly i).2 = (Mirror.Q.component (fun n => z^n) i).im := by
  obtain ⟨a,b⟩ := val_qblock z s 0 Mirror.Q.qa
  obtain ⟨c,d⟩ := val_qblock z s 4 Mirror.Q.qb
  simp only [qpoly,Mirror.Q.component]
  split
  · simp only [val_add,Complex.add_re,Complex.add_im,a,b,c,d,and_self]
  · split
    · simp only [val_add,val_neg,a,b,c,d,Complex.mul_re,Complex.mul_im,Complex.neg_re,
        Complex.neg_im,Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im]
      constructor <;> ring
    · exact val_qblock z s 2 Mirror.Q.qc

#print axioms val_qblock
#print axioms val_qpoly
end Bolza.Cert
