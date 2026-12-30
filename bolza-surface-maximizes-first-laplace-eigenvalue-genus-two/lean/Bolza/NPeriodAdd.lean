import NPeriodReach

/-! # Addition of periods by a single regular loop

Move the second loop along a connector. The two traversals of the
connector cancel. If the connector arrives on the other sheet, apply
the deck involution and reverse the second loop, preserving its periods.
-/
namespace Bolza.Geo.PeriodWalk
open PC.MarkedCycles
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {P : Quintic}

def Can (P : Quintic) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ p : PeriodWalk P, p.x 1 = p.x 0 ∧ p.y 1 = p.y 0 ∧ ∀ a b, p.period a b = f a b

variable {f g : ℂ → ℂ → ℂ}

theorem Can.neg (h : Can P f) : Can P (-f) := by
  obtain ⟨p,x,y,period⟩ := h
  refine ⟨p.flip,x,congrArg Neg.neg y,fun a b => ?_⟩
  rw [period_flip,period]
  rfl

/-- Move the initial endpoint onto the prescribed sheet. -/
theorem orient (p q : PeriodWalk P) (h : p.x 1 = q.x 0)
    (hx : q.x 1 = q.x 0) (hy : q.y 1 = q.y 0) :
    ∃ r : PeriodWalk P, r.x 0 = p.x 1 ∧ r.y 0 = p.y 1 ∧
      r.x 1 = p.x 1 ∧ r.y 1 = p.y 1 ∧ ∀ a b, r.period a b = q.period a b := by
  have k : p.y 1 ^ 2 = q.y 0 ^ 2 := by
    rw [p.onCurve 1 (by simp),q.onCurve 0 (by simp),h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with e|e
  · exact ⟨q,h.symm,e.symm,hx.trans h.symm,hy.trans e.symm,fun _ _ => rfl⟩
  · refine ⟨q.flip.rev,?_,?_,?_,?_,fun a b => ?_⟩
    · simp [rev,time,flip,hx,h]
    · simp [rev,time,flip,hy,e]
    · simp [rev,time,flip,h]
    · simp [rev,time,flip,e]
    · rw [period_rev,period_flip,neg_neg]

theorem Can.move (h : Can P g) (p : PeriodWalk P) :
    ∃ q : PeriodWalk P, q.x 0 = p.x 1 ∧ q.y 0 = p.y 1 ∧
      q.x 1 = p.x 1 ∧ q.y 1 = p.y 1 ∧ ∀ a b, q.period a b = g a b := by
  obtain ⟨r,hx,hy,k⟩ := h
  have ne (q : PeriodWalk P) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : P.f (q.x t) ≠ 0 :=
    (q.onCurve t ht) ▸ pow_ne_zero _ (q.nonzero t ht)
  obtain ⟨m,hm,hm'⟩ := reach (ne p 1 (by simp)) (ne r 0 (by simp))
  obtain ⟨n,x,y⟩ : ∃ n : PeriodWalk P, n.x 0 = p.x 1 ∧ n.y 0 = p.y 1 ∧ n.x 1 = r.x 0 := by
    have e : m.y 0 ^ 2 = p.y 1 ^ 2 := by
      rw [m.onCurve 0 (by simp),p.onCurve 1 (by simp),hm]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with b|b
    · exact ⟨m,hm,b,hm'⟩
    · exact ⟨m.flip,hm,by simp [flip,b],hm'⟩
  obtain ⟨s,h₀,k₀,h₁,k₁,t⟩ := n.orient r y.2 hx hy
  let l := n.join s h₀.symm k₀.symm
  have a : l.x 1 = n.rev.x 0 := by rw [show l.x 1 = s.x 1 from join_x1 _ _ _ _,h₁];simp [rev,time]
  have b : l.y 1 = n.rev.y 0 := by rw [show l.y 1 = s.y 1 from join_y1 _ _ _ _,k₁];simp [rev,time]
  refine ⟨l.join n.rev a b,?_,?_,?_,?_,fun u v => ?_⟩
  · simp [l,x]
  · simp [l,y.1]
  · simp [rev,time,x]
  · simp [rev,time,y.1]
  · rw [period_join,period_rev]
    dsimp only [l]
    rw [period_join,t,k]
    ring

theorem Can.add (h : Can P f) (k : Can P g) : Can P (f+g) := by
  obtain ⟨p,x,y,t⟩ := h
  obtain ⟨q,h₀,k₀,h₁,k₁,e⟩ := k.move p
  refine ⟨p.join q h₀.symm k₀.symm,?_,?_,fun a b => ?_⟩
  · rw [join_x1,join_x0,h₁,x]
  · rw [join_y1,join_y0,k₁,y]
  · rw [period_join,t,e]
    rfl

#print axioms Can.add
end
end Bolza.Geo.PeriodWalk
