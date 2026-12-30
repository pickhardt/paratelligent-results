import GSPolynomials
import ClusterScalar

/-! # Exact witness transforms from unshifted moment coordinates

The four equalities are integer coefficient checks. They certify the
entire polynomial identities, with the same scale on both channels. -/
namespace Klein.Moments
open Quad Scalar
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 42000

def translated : Poly := [-2677932906600000,S]

theorem transfer {l p : Poly} {m : ℤ}
    (h : sc (denominator*m) (compose translated p) = sc (S^p.length) (linear l 0)) :
    poly p m = expand l 0 := by
  funext x
  rw [← linear_eq,poly,hom]
  have e : ev translated x / S = x - cutoff := by
    norm_num [translated,ev,S,cutoff]
    ring
  have k := congrArg (fun u => ev u x) h
  change ev (sc (denominator*m) (compose translated p)) x =
      ev (sc (S^p.length) (linear l 0)) x at k
  rw [evalSc,evalCompose,e,evalSc,Int.cast_pow,Int.cast_mul] at k
  apply (eq_div_iff (by norm_num [denominator] : (denominator:ℝ) ≠ 0)).mpr
  apply mul_left_cancel₀ (pow_pos sPos p.length).ne'
  convert k using 1
  ring

theorem varianceQ_eq : poly Signs.varianceQ variance.qm = expand variance.q 0 :=
  transfer (by decide +kernel)

theorem varianceT_eq : poly Signs.varianceT variance.tm = expand variance.t 0 :=
  transfer (by decide +kernel)

theorem firstQ_eq : poly Signs.firstQ first.qm = expand first.q 0 :=
  transfer (by decide +kernel)

theorem firstT_eq : poly Signs.firstT first.tm = expand first.t 0 :=
  transfer (by decide +kernel)

#print axioms varianceQ_eq
#print axioms firstT_eq
end
end Klein.Moments
