import HSBasis
namespace Klein.KMP
open Moments Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

private theorem algebra (a b c d e f g h i j k l m n o p : ℝ) :
    (t*a+s*b)*(t*i+s*j) + (t*c*(t*k)+t*d*(t*l)) + (t*e*(t*m)+t*f*(t*n)) +
    (t*c*(t*k)+t*d*(t*l)+ (-(t*a)+s*b)*(-(t*i)+s*j) + (t*g*(t*o)+t*h*(t*p))) +
    (t*e*(t*m)+t*f*(t*n)+(t*g*(t*o)+t*h*(t*p))+2*s*b*(2*s*j)) =
    i*a+j*b+k*c+l*d+m*e+n*f+o*g+p*h := by
  linear_combination 2*(a*i+c*k+d*l+e*m+f*n+g*o+h*p)*t_sq + 6*(b*j)*s_sq

theorem gram (v w : V) :
    ∑ j, ∑ i, RCLike.re (conj (mat v i j) * mat w i j) = ⟪v,w⟫_ℝ := by
  simp [Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_eight, mat,
    Complex.mul_re, off]
  exact algebra (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)

theorem pairing (b : Basis3) (v w : V) :
    ⟪v,w⟫_ℝ = ∑ i, RCLike.re ⟪X v (b i), X w (b i)⟫_ℂ := by
  have e (a : Basis3) : ∑ i, RCLike.re ⟪X v (a i), X w (a i)⟫_ℂ =
      (LinearMap.trace ℂ U ((X v).comp (X w))).re := by
    refine Eq.trans ?_ (trace_in a ((X v).comp (X w)))
    apply sum_congr rfl
    intro i _
    exact congrArg (fun z : ℂ => RCLike.re z) (sym v (a i) (X w (a i)))
  refine Eq.trans (gram v w).symm (Eq.trans ?_ ((e std).trans (e b).symm))
  apply sum_congr rfl
  intro j _
  rw [← std.sum_inner_mul_inner (X v (std j)) (X w (std j)),map_sum]
  apply sum_congr rfl
  intro i _
  have e (z : V) : ⟪std i,X z (std j)⟫_ℂ = mat z i j := matrix_entry _ i j
  rw [← e v,← e w,inner_conj_symm]

def system : Coordinates := ⟨X,sym,traceless,pairing⟩
#print axioms system
end
end Klein.KMP
