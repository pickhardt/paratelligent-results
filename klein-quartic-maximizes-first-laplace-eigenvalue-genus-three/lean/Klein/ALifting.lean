import ADrawCover
import AAtlas

/-! # Uniqueness of continuous lifts on a real interval
Two different lifts over a common point are separated by at least the
shortest positive length. The intermediate value theorem then propagates
equality from any one parameter to all parameters. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

theorem lift_unique (C : Cycles l) (x : C.Point) {p q : ℝ → Space}
    (cp : Continuous p) (cq : Continuous q) (hp : ∀ t, upper (p t)) (hq : ∀ t, upper (q t))
    (over : ∀ t, C.proj x (p t) = C.proj x (q t)) {s : ℝ} (e : p s = q s) (t : ℝ) :
    p t = q t := by
  obtain ⟨r,hr,lo⟩ := C.toFamily.shortest
  have one : (1:ℝ) < cosh r := by
    rw [← Real.cosh_zero,cosh_lt_cosh,abs_zero,abs_of_pos hr]; exact hr
  let f := fun b => lor (p b) (q b)
  have cf : Continuous f := by unfold f lor Lifted.dot; fun_prop
  have gap (y : ℝ) (ne : p y ≠ q y) : cosh r ≤ f y := by
    obtain ⟨n,m,h,a⟩ := C.toCover.motion (hp y) (hq y) (over y) ne
    have k := (lo n).trans (le_mul_of_one_le_left (C.positiveLength n).le
      (show (1:ℝ) ≤ m by exact_mod_cast h))
    exact le_trans (by rw [cosh_le_cosh,abs_of_pos hr,abs_of_pos (hr.trans_le k)];exact k) a
  classical
  by_contra ne
  have hs : f s = 1 := by unfold f; rw [e];exact (hq s).1
  have u := gap t ne
  obtain ⟨y,_,hy⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ s) (Set.mem_univ t)
    cf.continuousOn (show (1+cosh r)/2 ∈ Set.Icc (f s) (f t) by constructor <;> linarith)
  by_cases z : p y = q y
  · have eq : f y = 1 := by unfold f; rw [z];exact (hq y).1
    linarith
  · linarith only [one,hy,gap y z]

#print axioms lift_unique
end
end Klein.Pants.Weave.Paving
