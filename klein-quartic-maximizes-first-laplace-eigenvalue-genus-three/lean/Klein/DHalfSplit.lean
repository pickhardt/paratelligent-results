import DGeodesic
import DSide
import DNet

/-! # Crossing a shared perpendicular inside a collar

Two half-tiles meeting on a perpendicular develop on opposite sides
of the vertical axis. If their endpoints have nonnegative height and
lie in an open ball, their intersection point with this axis does too.
-/
namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem split_x (p q : UnitVector)
    (opp : (0 ≤ p.x ∧ q.x ≤ 0) ∨ (p.x ≤ 0 ∧ 0 ≤ q.x)) :
    ∃ r : UnitVector, r.x = 0 ∧ PlaneMix p q r := by
  rcases opp with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact split_mix p q UnitVector.x ⟨0,1,0,fun _ => by ring⟩ hp hq
  · obtain ⟨r,h,m⟩ := split_mix p q (fun u => -u.x)
      ⟨0,-1,0,fun _ => by ring⟩ (neg_nonneg.mpr hp) (neg_nonpos.mpr hq)
    exact ⟨r,neg_eq_zero.mp h,m⟩

theorem split_y (p q : UnitVector) (hp : 0 ≤ p.y) (hq : q.y ≤ 0) :
    ∃ r : UnitVector, r.y = 0 ∧ PlaneMix p q r :=
  split_mix p q UnitVector.y ⟨0,0,1,fun _ => by ring⟩ hp hq

theorem split_perpendicular (p q : UnitVector) {R : ℝ} (hp : dist p base < R)
    (hq : dist q base < R) (hy : 0 ≤ p.y) (hy' : 0 ≤ q.y)
    (opp : (0 ≤ p.x ∧ q.x ≤ 0) ∨ (p.x ≤ 0 ∧ 0 ≤ q.x)) :
    ∃ r : UnitVector, r ∈ Metric.ball base R ∧ 0 ≤ r.y ∧ r.x = 0 ∧
      dist p r + dist r q = dist p q := by
  obtain ⟨r,h,m⟩ := split_x p q opp
  have y : PlaneLinear UnitVector.y := ⟨0,0,1,fun _ => by ring⟩
  exact ⟨r,m.ball base hp hq,m.nonneg y hy hy',h,m.split⟩

theorem place_upper (p : Marking) (v : Fin 4) (c : Bool)
    (F : UnitVector ≃ᵢ UnitVector) (x y : Hull) :
    dist (place p v c x) (place p v c y) ≤
      dist (F (develop (corners (width p) v) x)) (F (develop (corners (width p) v) y)) := by
  rw [F.dist_eq,← chord_dist]
  exact (net p).realized (.inside ..)

theorem place_seam_any (p : Marking) (v : Fin 4) (c d : Bool)
    (x : Hull) (j : Fin 3)
    (h : LiesOn (2 * (j.val : Fin 6) - 1) x ∨ LiesOn (2 * (j.val : Fin 6) + 1) x) :
    place p v c x = place p v d x := by
  by_cases eq : c = d
  · rw [eq]
  have e : d = !c := by cases c <;> cases d <;> simp_all
  subst d
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, LiesOn (2 * (i.val : Fin 6) + 1) x := by
    rcases h with h|h
    · have a : ∀ k : Fin 3, 2 * (((k+2).val) : Fin 6) + 1 = 2 * (k.val : Fin 6) - 1 :=
        by decide
      exact ⟨j+2,by rw [a]; exact h⟩
    · exact ⟨j,h⟩
  obtain ⟨t,_,rfl⟩ := hi.seam
  exact seams p v c i t

#print axioms split_perpendicular
end
end Klein.Hexagonal
