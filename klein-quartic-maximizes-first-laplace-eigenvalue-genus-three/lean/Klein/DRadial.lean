import DOrbit
import CTiling

/-! Truncate the distance to a lifted center below the first jump
whose domain misses the center. This gives a global lower bound on
the chain metric, even for chains with no bound on their length. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def Carries (p : Marking) (x : Raw) (R : ℝ) :=
  ∀ y z : Raw, sheet x = sheet y → dist (view p x) (view p y) < R →
    ((net p).leg y z 0 ∨ (net p).leg z y 0) →
    ∃ u, Free p x u ∧ sheet u = sheet z ∧
      dist (view p u) (view p z) ≤ dist (view p x) (view p y)

variable {p : Marking} {x y z : Raw} {R : ℝ}

theorem common_radius (h : ∀ x, ∃ R, 0 < R ∧ Carries p x R) (x : Raw) :
    ∃ R, 0 < R ∧ ∀ y, Free p x y → Carries p y R := by
  let P := fun i R => ∀ y, Free p x y → sheet y = i → Carries p y R
  have small : ∀ i a b, a ≤ b → P i b → P i a := by
    intro i a b ab t y k e z w u d l
    exact t y k e z w u (lt_of_lt_of_le d ab) l
  have ex : ∀ i, ∃ R, 0 < R ∧ P i R := by
    intro i
    by_cases c : ∃ y, Free p x y ∧ sheet y = i
    · obtain ⟨y,hy,rfl⟩ := c
      obtain ⟨R,hR,k⟩ := h y
      refine ⟨R,hR,?_⟩
      intro z hz e u v s d l
      have a := free_trans (Chain.back hz) hy
      have b := free_view a e
      rw [b] at d ⊢
      obtain ⟨w,hw,sw,dw⟩ := k u v (e.symm.trans s) d l
      exact ⟨w,free_trans a hw,sw,dw⟩
    · exact ⟨1,zero_lt_one,fun y a b => (c ⟨y,a,b⟩).elim⟩
  obtain ⟨R,hR,t⟩ := uniform_finite small ex
  exact ⟨R,hR,fun y hy => t _ y hy rfl⟩

def radial (p : Marking) (x : Raw) (R : ℝ) (y : Raw) : ℝ := by
  classical
  exact if h : ∃ u, Free p x u ∧ sheet u = sheet y then
    min R (dist (view p (Classical.choose h)) (view p y)) else R

theorem radial_at (h : Free p x z) (k : sheet z = sheet y) :
    radial p x R y = min R (dist (view p z) (view p y)) := by
  unfold radial
  split
  · rename_i e
    obtain ⟨a,b⟩ := Classical.choose_spec e
    rw [free_view (free_trans (Chain.back a) h) (b.trans k.symm)]
  · rename_i e
    exact (e ⟨z,h,k⟩).elim

theorem radial_le : radial p x R y ≤ R := by
  unfold radial
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem radial_witness (h : radial p x R y < R) :
    ∃ z, Free p x z ∧ sheet z = sheet y ∧
      radial p x R y = dist (view p z) (view p y) := by
  unfold radial at h
  split at h
  · rename_i e
    obtain ⟨a,b⟩ := Classical.choose_spec e
    exact ⟨_,a,b,(radial_at a b).trans (min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le)⟩
  · exact (lt_irrefl _ h).elim

theorem radial_step (k : ∀ w, Free p x w → Carries p w R)
    {a : ℝ} (h : (net p).leg y z a ∨ (net p).leg z y a) :
    radial p x R z ≤ radial p x R y + a := by
  have ha : 0 ≤ a := h.elim (net p).nonneg (net p).nonneg
  rcases (radial_le (p:=p) (x:=x) (R:=R) (y:=y)).eq_or_lt with e|e
  · rw [e]
    exact radial_le.trans (le_add_of_nonneg_right ha)
  obtain ⟨w,hw,sw,dw⟩ := radial_witness e
  rw [dw] at e ⊢
  by_cases zero : a = 0
  · subst a
    obtain ⟨u,hu,su,du⟩ := k w hw y z sw e h
    rw [radial_at (free_trans hw hu) su,add_zero]
    exact (min_le_right _ _).trans du
  have paid {u v : Raw} (g : (net p).leg u v a) :
      sheet u = sheet v ∧ dist (view p u) (view p v) = a := by
    change Leg (width p) (shift p) _ _ _ at g
    cases g with
    | inside => exact ⟨rfl,(chord_dist _ _ _).symm⟩
    | seam | stitch => exact (zero rfl).elim
  have one : sheet y = sheet z ∧ dist (view p y) (view p z) = a := by
    rcases h with t|t
    · exact paid t
    · exact ⟨(paid t).1.symm,(dist_comm _ _).trans (paid t).2⟩
  rw [radial_at hw (sw.trans one.1),← one.2]
  exact (min_le_right _ _).trans (dist_triangle _ _ _)

theorem radial_bound (hr : 0 < R) (k : ∀ w, Free p x w → Carries p w R)
    (y : Raw) : radial p x R y ≤ (net p).gap x y := by
  have h := Chain.bound (N:=net p) (F:=radial p x R)
    (fun l => ⟨radial_step k (.inl l),radial_step k (.inr l)⟩) x y
  have h0 : radial p x R x = 0 := by
    rw [radial_at (.stay x) rfl,dist_self,min_eq_right hr.le]
  rwa [h0,sub_zero] at h

#print axioms radial_bound
end
end Klein.Hexagonal
