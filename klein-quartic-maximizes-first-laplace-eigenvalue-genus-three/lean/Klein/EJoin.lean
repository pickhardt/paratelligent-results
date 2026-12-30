import ERod
import DMatch

/-! # The congruence check in the metric quotient
Each exiting port meets an entering port across the specified cuff.
Either ordering of the two pants is allowed.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def Follows (A B : Port) (i : Fin 6) :=
  ((A.1,A.2+1) = origin i ∧ B = target i) ∨
  ((A.1,A.2+1) = target i ∧ B = origin i)

instance (A B : Port) (i : Fin 6) : Decidable (Follows A B i) := by
  unfold Follows
  infer_instance

theorem exit_coord (r : Rod) : signed (!r.pos) (len r.stop) = (r.v : ℝ) * scale := by
  cases h : r.pos <;> simp [Rod.v,h,signed,len]

theorem entry_coord (r : Rod) :
    ∃ m : ℤ, signed (!r.pos) (4*scale - len r.start) =
      (4 + (r.u : ℝ)) * scale + m * (8*scale) := by
  cases h : r.pos
  · refine ⟨0,?_⟩
    simp [Rod.u,h,signed,len]
    ring
  · refine ⟨-1,?_⟩
    simp [Rod.u,h,signed,len]
    ring

theorem fits_match (r s : Rod) (k : Code) (v : ℝ)
    (hv : ∃ n : ℤ, v = (digit k:ℝ)*scale + n*(8*scale))
    (h : fits r s k) :
    matchAt (4*scale) v (!r.pos) (!s.pos) (len r.stop) (4*scale - len s.start) := by
  obtain ⟨n,rfl⟩ := hv
  obtain ⟨m,hm⟩ := entry_coord s
  obtain ⟨t,ht⟩ : (8:ℤ) ∣ 4+r.v+s.u-digit k := Int.dvd_of_emod_eq_zero h
  have he := congrArg (fun a : ℤ => (a : ℝ)) ht
  dsimp only at he
  push_cast at he
  refine ⟨leave_mem r,enter_mem s,t+m-n,?_⟩
  rw [exit_coord,hm]
  push_cast
  linarith only [congrArg (· * scale) he]

theorem join_points (p : Marking) (A B : Port) (i : Fin 6) (r s : Rod) (k : Code)
    (hw : width p i = 4*scale)
    (hv : ∃ n : ℤ, shift p i = (digit k:ℝ)*scale + n*(8*scale))
    (f : Follows A B i) (h : fits r s k) :
    place p A.1 (!r.pos) (leave A.2 r) = place p B.1 (!s.pos) (enter B.2 s) := by
  have hh := fits_match _ _ _ _ hv h
  change (net p).point (bank (A.1,A.2+1) (!r.pos) (4*scale) (len r.stop)) =
    (net p).point (bank B (!s.pos) (4*scale) (4*scale-len s.start))
  rcases f with ⟨x,y⟩ | ⟨x,y⟩
  · rw [x,y,← hw]
    apply cuffs
    rw [hw]
    exact hh
  · rw [x,y,← hw]
    symm
    apply cuffs
    rw [hw]
    exact match_swap.mp hh

#print axioms join_points
end
end Klein.Hexagonal.KleinMap
