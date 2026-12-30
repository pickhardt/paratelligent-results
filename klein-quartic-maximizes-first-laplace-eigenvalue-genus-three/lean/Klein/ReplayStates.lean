import ReplayCell
import ReplayLink
import ReplayMath
/-! Interval evaluation of the eight or sixteen sign states of each
trace. Seam factors, gradients and radii are shared across all states. -/

namespace Klein.Play
open Klein.Box hiding Region
open Klein.Fix Tetra Real
set_option maxHeartbeats 3000000

def Hyp.Tracks (v : Hyp) (x : Point) : Prop :=
  ∀ k, (v k).1.Has (cosh (x k)) ∧ (v k).2.Has (sinh (x k))

theorem hyp_has {x : V} {z : Point} (h : Tracks x z) : Hyp.Tracks (hyp x) z := by
  intro i
  simp only [hyp,tab_get]
  split
  · rename_i e
    rw [show cuff i.val = i by apply Fin.ext; exact Nat.mod_eq_of_lt e]
    exact (h i).hyper
  · exact (h i).hyper

theorem link_has {v : Hyp} {r : V} {z y : Point} (hv : Hyp.Tracks v z) (hr : Tracks r y)
    (i m j : ℕ) :
    let s := pick (links v r i) i m j
    s.factor.Has ((link i m j).factor z) ∧ Tracks s.grad ((link i m j).grad z) ∧
      s.err.Has ((link i m j).remainder y) := by
  simp only [pick,links,tab_get]
  split
  · rename_i e
    refine seamWith_correct hv hr (link i m j) ?_
    simp only [link,sign,e]
    split <;> simpa using B.one_has
  · rename_i e
    refine seamWith_correct hv hr (link i m j) ?_
    simp only [link,sign]
    cases a : m.testBit j <;> cases b : m.testBit ((j+1)%count i) <;>
      simp [a,b] at e ⊢ <;> exact B.one_has.neg

theorem off_has {x : V} {z : Point} (h : Tracks x z) (i m j : ℕ) :
    (off x i m j).Has (offset i m j z) :=
  (cross_has i m j).half.mul ((h _).add ((shift_has i j).mul (h _)))

def State.Rep (s : State) (p : Route) (x r : Point) : Prop :=
  s.z.Has (exp (p.value x)) ∧ Tracks s.v (p.grad x) ∧ s.rem.Has (p.remainder r)

theorem state_has {v : Hyp} {x r : V} {z y : Point} (hv : Hyp.Tracks v z)
    (hx : Tracks x z) (hr : Tracks r y) (h : Box.Positive z) (i m : ℕ) :
    (stateB x (links v r i) i m).Rep (route i m) z y := by
  have hl := link_has hv hr i m
  unfold State.Rep
  rw [Tetra.state i m h]
  simp only [stateB,List.map_map,Function.comp_def,cache_eq]
  refine ⟨?_,?_,?_⟩
  · rw [show ∀ u : ℝ, 1/2 * u = u/2 from fun u => by ring]
    exact (sum_has _ (off_has hx i m)).exp.half.mul (prod_has _ fun j => (hl j).1)
  · intro k
    simp only [route,Route.grad,Pi.add_apply,pointSum,List.map_map,Function.comp_def]
    exact (sum_has _ fun j => delta_has i m j k).add (sum_has _ fun j => (hl j).2.1 k)
  · simp only [route,Route.remainder,List.map_map,Function.comp_def]
    exact sum_has _ fun j => (hl j).2.2
end Klein.Play
