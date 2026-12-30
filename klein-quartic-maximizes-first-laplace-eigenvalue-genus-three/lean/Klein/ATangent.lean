import MCRibbon

/-! # Periodicity of the tangent and the actual terminal times -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

theorem periodic_tangent (a : Cycles l) (i : ℕ) : Function.Periodic (a.tangent i) (l i) := by
  intro s
  obtain ⟨r,h,lo⟩ := a.toFamily.shortest
  let t := r/3
  have p : 0 < t := by unfold t; positivity
  have e : ray t (a.tangent i (s+l i)) = ray t (a.tangent i s) := by
    by_contra ne
    have eq : a.proj (a.path i (s+l i)) (ray t (a.tangent i (s+l i))) =
        a.proj (a.path i (s+l i)) (ray t (a.tangent i s)) := by
      rw [a.exponential,add_right_comm s (l i),a.primitive i,a.primitive i,a.exponential]
    have I := a.speed i (s+l i)
    have J := a.speed i s
    obtain ⟨d,n,hn,w⟩ := a.toCover.motion (valid I t) (valid J t) eq ne
    have b := w.trans (triangle I J t t)
    have u : l d ≤ (n:ℝ)*l d :=
      le_mul_of_one_le_left (a.positiveLength d).le (by exact_mod_cast hn)
    rw [cosh_le_cosh,abs_of_nonneg ((a.positiveLength d).le.trans u),
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),abs_of_pos p] at b
    unfold t at b
    linarith only [b,u,lo d,h]
  have nz := (sinh_pos_iff.mpr p).ne'
  exact Prod.ext (mul_left_cancel₀ nz (congrArg (fun x => x.2.1) e))
    (mul_left_cancel₀ nz (congrArg (fun x => x.2.2) e))

namespace Marks
variable (m : Marks a i j k)

def stop (x : Arc) := m.atTime x (m.width x)

theorem stop_read (x : Arc) {T : Type} (f : ℝ → T)
    (h : Function.Periodic f (l (carrier (i:=i) (j:=j) (k:=k) x.1))) :
    f (m.stop x) = f (m.interval x.1).s := by
  obtain ⟨t,b⟩ := x
  let n := carrier (i:=i) (j:=j) (k:=k) t
  let u := m.interval t
  rw [stop,atTime,widthAt]
  change f (advance u.r (u.width b) (b ^^ m.swap t)) = f u.s
  have q : Function.Periodic f (l n) := h
  have left : f (u.r + arc (l n) u.r u.s) = f u.s := by
    unfold arc
    split
    · rw [add_sub_cancel]
    · rw [← add_assoc,add_sub_cancel,q]
  cases e : m.swap t with
  | true =>
    have w : u.r = u.s := m.swapped t e
    cases b
    · change f (u.r + -(u.width false)) = _
      rw [show u.r + -(u.width false) = u.s - l n by
        simp [Interval.width,arc,w,n,sub_eq_add_neg], q.sub_eq]
    · change f (u.r + u.width true) = _
      simp [Interval.width,arc,w]
  | false =>
    cases b
    · exact left
    · change f (u.r + -(l n - arc (l n) u.r u.s)) = _
      rw [show u.r + -(l n - arc (l n) u.r u.s) = u.r + arc (l n) u.r u.s - l n by ring,
        q.sub_eq,left]
#print axioms stop_read
end Marks
end
end Klein.Primitive.Lifted.Darts
