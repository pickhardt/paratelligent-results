import FixTrans
import FixSqrt
import BoxState
/-!
A certified seam evaluation from the three pairs of hyperbolic values.
The gradient is expressed through the addition formulas, so it requires
no further transcendental evaluations. The factor, gradient and error
use the identical coordinate conventions as Box.Link.
-/

namespace Klein.Fix.B

theorem Has.hyper {a : B} {x : ℝ} (h : a.Has x) :
    a.hyper.1.Has (Real.cosh x) ∧ a.hyper.2.Has (Real.sinh x) := by
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,← one_div]
  exact ⟨(h.exp.add (one_has.div h.exp)).half, (h.exp.sub (one_has.div h.exp)).half⟩
end Klein.Fix.B

namespace Klein.Play
open Klein.Box Klein.Fix Real
set_option maxHeartbeats 2800000

private theorem entry_has {i j : Fin 12} {v : B} {u : ℝ} (h : v.Has u) :
    (entry i v j).Has (basis i u j) := by
  unfold entry basis
  split
  · exact h
  · exact B.zero_has

private theorem parts (a : Link) (z : Point) :
    let p := sinh (a.plusArg z) / cosh (a.plusArg z)
    let q := sinh (a.minusArg z) / cosh (a.minusArg z)
    let d := (cosh (z a.i)*cosh (z a.j)+cosh (z a.k)) +
        a.sign*(sinh (z a.i)*sinh (z a.j))
    let t := sinh (z a.i)*cosh (z a.j) + a.sign*(cosh (z a.i)*sinh (z a.j))
    (p+q)/4 = t/d/2 ∧ (p-q)/4 = sinh (z a.k)/d/2 := by
  have e : a.plusArg z + a.minusArg z = z a.i + a.sign*z a.j := by
    unfold Link.plusArg Link.minusArg; ring
  have f : a.plusArg z - a.minusArg z = z a.k := by
    unfold Link.plusArg Link.minusArg; ring
  have g : sinh (a.plusArg z)*cosh (a.minusArg z)+cosh (a.plusArg z)*sinh (a.minusArg z) =
      sinh (z a.i)*cosh (z a.j)+a.sign*(cosh (z a.i)*sinh (z a.j)) := by
    rw [← sinh_add,e,sinh_add]
    have sy : a.sign = 1 ∨ a.sign = -1 := by
      have h : (a.sign-1)*(a.sign+1) = 0 := by linarith only [a.sq]
      rcases mul_eq_zero.mp h with l|r
      · left; linarith
      · right; linarith
    rcases sy with l|r
    · simp [l]
    · simp [r]
  have j : sinh (a.plusArg z)*cosh (a.minusArg z)-cosh (a.plusArg z)*sinh (a.minusArg z) =
      sinh (z a.k) := by rw [← sinh_sub,f]
  have d : (cosh (z a.i)*cosh (z a.j)+cosh (z a.k)) +
        a.sign*(sinh (z a.i)*sinh (z a.j)) =
        2*(cosh (a.plusArg z)*cosh (a.minusArg z)) := by
    linarith only [a.pair z]
  have p := cosh_pos (a.plusArg z)
  have q := cosh_pos (a.minusArg z)
  dsimp only
  rw [d,← g,← j]
  constructor <;> field_simp <;> ring_nf
  simp

theorem seamWith_correct {v : Fin 12 → B × B} {r : Fin 12 → B} {z y : Point}
    (hv : ∀ i, (v i).1.Has (cosh (z i)) ∧ (v i).2.Has (sinh (z i)))
    (hr : ∀ i, (r i).Has (y i)) (a : Link) {s : B} (hs : s.Has a.sign) :
    let l := seamWith v r a.i a.j a.k s
    l.factor.Has (a.factor z) ∧ (∀ i, (l.grad i).Has (a.grad z i)) ∧
      l.err.Has (a.remainder y) := by
  obtain ⟨ci,si⟩ := hv a.i
  obtain ⟨cj,sj⟩ := hv a.j
  obtain ⟨ck,sk⟩ := hv a.k
  have ch := (ci.mul cj).add ck
  have sh := si.mul sj
  have d := ch.add (hs.mul sh)
  have u := (((si.mul cj).add (hs.mul (ci.mul sj))).div d).half
  refine ⟨(((ch.div sh).add hs).half).sqrt,?_,?_⟩
  · intro i
    have gi := u.sub (ci.div si).half
    have gj := (hs.mul u).sub (cj.div sj).half
    have gk := (sk.div d).half
    have t := ((entry_has (i:=a.i) (j:=i) gi).add
      (entry_has (i:=a.j) (j:=i) gj)).add (entry_has (i:=a.k) (j:=i) gk)
    obtain ⟨l,h⟩ := parts a z
    simp only [Link.grad,Pi.add_apply,mul_div_assoc a.sign,l,h]
    exact t
  · have rad := ((hr a.i).add (hr a.j)).add (hr a.k)
    have t := ((rad.mul rad).divNat 8 (by decide)).add
      ((B.rat_has 211 10000).mul (((hr a.i).mul (hr a.i)).add ((hr a.j).mul (hr a.j))))
    rw [Link.remainder]
    simp only [sq]
    norm_num at t ⊢
    exact t

theorem seam_correct {x r : Fin 12 → B} {z y : Point}
    (hx : ∀ i, (x i).Has (z i)) (hr : ∀ i, (r i).Has (y i))
    (a : Link) {s : B} (hs : s.Has a.sign) :
    let l := seam x r a.i a.j a.k s
    l.factor.Has (a.factor z) ∧ (∀ i, (l.grad i).Has (a.grad z i)) ∧
      l.err.Has (a.remainder y) :=
  seamWith_correct (v:=fun i => (x i).hyper) (fun i => (hx i).hyper) hr a hs

#print axioms seam_correct
end Klein.Play
