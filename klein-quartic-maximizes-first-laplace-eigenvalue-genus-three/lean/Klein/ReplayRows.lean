import ReplayStates
/-! Each evaluated state contributes one weight and one tangent
vector. Cache both at the granularity of a complete circuit. -/

namespace Klein.Play
open Klein.Box hiding Region
open Klein.Fix Tetra Real Finset
set_option maxHeartbeats 380000

def Includes (p : Pair) (q : Row) := Tracks p.1 q.a ∧ p.2.Has q.b

theorem summed_has {n : ℕ} {f : ℕ → B} {g : ℕ → ℝ} {v : ℕ → V} {u : ℕ → Point}
    (a : ∀ j, (f j).Has (g j)) (b : ∀ j, Tracks (v j) (u j)) :
    Tracks (summed n f v) (combineRows n g u) := by
  rw [summed,cache_eq]
  exact fun k => total_has _ fun i _ => (a i).mul (b i k)

theorem lowerTerm_has {s : State} {p : Route} {r : V} {b : Cell}
    (h : s.Rep p b.center b.radius) (hr : Tracks r b.radius) :
    let d := support (p.grad b.center) b.radius
    let e := exp (p.value b.center)*exp (p.remainder b.radius)
    (lowerTerm r s).1.Has (-(e*(sinh d/d))) ∧
      (lowerTerm r s).2.Has (e*cosh d) := by
  have e := h.1.mul h.2.2.exp
  have d := support_has h.2.1 hr
  exact ⟨(e.mul (d.hyper.2.div d)).neg,e.mul d.hyper.1⟩

theorem upperB_correct {w : Word} {b : Cell} {t : Tab State}
    (rep : ∀ j, (t.get j).Rep (w.term j) b.center b.radius) :
    Includes (upperB w.n t) (w.upper b) := by
  have a : (totalB (fun j => (t.get j).z) w.n).Has (w.value b.center) :=
    total_has _ fun i _ => (rep i).1
  have c : (B.rat 2095001 1000000).Has (2.095001:ℝ) := by
    convert B.rat_has 2095001 1000000 using 1; norm_num
  exact ⟨summed_has (g:=w.weight b) (u:=w.v b) (fun j => (rep j).1) (fun j => (rep j).2.1),
    a.mul (c.cosh.div a).log⟩

theorem lowerB_correct {w : Word} {b : Cell} {t : Tab State} {r : V}
    (rep : ∀ j, (t.get j).Rep (w.term j) b.center b.radius) (hr : Tracks r b.radius) :
    Includes (lowerB w.n t r) (w.lower b) := by
  have c : (B.rat 1964659 1000000).Has (1.964659:ℝ) := by
    convert B.rat_has 1964659 1000000 using 1; norm_num
  have h (j : ℕ) := lowerTerm_has (rep j) hr
  simp only [Includes,lowerB,tab_get,Word.lower]
  constructor
  · apply summed_has
    · exact fun j => (h j).1
    · exact fun j => (rep j).2.1
  · exact (total_has _ fun i _ => (h i).2).sub c.cosh

theorem circuit_has {x r : V} {v : Hyp} {b : Cell} (hx : Tracks x b.center)
    (hr : Tracks r b.radius) (hv : Hyp.Tracks v b.center)
    (h : Box.Positive b.center) (i : Fin 15) :
    Includes (circuit x r v (2*i.val)) ((word i).upper b) ∧
    Includes (circuit x r v (2*i.val+1)) ((word i).lower b) := by
  let t := tab (word i).n (stateB x (links v r i.val) i.val)
  have e (j : ℕ) : (t.get j).Rep ((word i).term j) b.center b.radius := by
    unfold t
    rw [tab_get]
    exact state_has hv hx hr h i.val j
  have eq₁ : circuit x r v (2*i.val) = upperB (word i).n t := by
    unfold circuit
    rw [show 2*i.val/2%15 = i.val by omega]
    exact if_pos (show 2*i.val%2 = 0 by omega)
  have eq₂ : circuit x r v (2*i.val+1) = lowerB (word i).n t r := by
    unfold circuit
    rw [show (2*i.val+1)/2%15 = i.val by omega]
    exact if_neg (show (2*i.val+1)%2 ≠ 0 by omega)
  rw [eq₁,eq₂]
  exact ⟨upperB_correct (w:=word i) (b:=b) (t:=t) e,
    lowerB_correct (w:=word i) (b:=b) (t:=t) e hr⟩
end Klein.Play
