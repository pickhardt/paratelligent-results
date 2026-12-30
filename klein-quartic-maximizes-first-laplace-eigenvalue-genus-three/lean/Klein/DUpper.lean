import DStar
import DHalfUpper

/-! # Exact gluing along a centered cuff

The paired developments cover the two half-balls. Their axes agree
in the quotient because the two signed displacements sum to zero.
A segment travelling between half-balls can thus be split at its axis
intersection with no additional cost.
-/
namespace Klein.Hexagonal.CuffStar
open Set UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

variable {p : Marking} {i : Fin 6} (C : CuffStar p i)

private def HalfCover (e : Bool) (R : ℝ) : Prop :=
  ∀ q ∈ Metric.ball base R, 0 ≤ signed e q.y → ∃ c x, C.ok e c ∧ C.coord e c x = q

private theorem half_cover : ∃ R > 0, ∀ e, C.HalfCover e R := by
  apply uniform_finite (P:=C.HalfCover)
  · exact fun _ _ _ le k q h => k q (lt_of_lt_of_le h le)
  intro e
  obtain ⟨R,hR,h⟩ := local_fill p (terminal i e) (C.s e) (C.slot e) (C.sign e)
  rw [terminal_edge] at h
  refine ⟨R,hR,?_⟩
  intro q hq hy
  let v := (collarTurn e).symm q
  have eq : collarTurn e v = q := (collarTurn e).apply_symm_apply q
  have d : v ∈ Metric.ball base R := by
    rw [Metric.mem_ball,← turn_dist e v,eq]
    exact hq
  have k : 0 ≤ v.y := by
    rw [← eq,turn_y] at hy
    simpa only [show ∀ b : Bool, ∀ r : ℝ, signed b (signed b r) = r by
      intro b r; cases b <;> simp [signed]] using hy
  obtain ⟨c,x,ok,hx⟩ := h v d k
  exact ⟨c,x,ok,(congrArg (collarTurn e) hx).trans eq⟩

theorem fill_radius :
    ∃ R > 0, ∀ q ∈ Metric.ball base R, ∃ x, C.live (sheet x) ∧ C.dev x = q := by
  obtain ⟨R,hR,h⟩ := C.half_cover
  refine ⟨R,hR,?_⟩
  intro q hq
  have t : ∃ e : Bool, 0 ≤ signed e q.y := by
    rcases le_total 0 q.y with u|u
    · exact ⟨true,u⟩
    · exact ⟨false,neg_nonneg.mpr u⟩
  obtain ⟨e,he⟩ := t
  obtain ⟨c,x,k,eq⟩ := h e q hq he
  exact ⟨raw i e c x,⟨e,rfl,k⟩,(C.dev_raw e c x).trans eq⟩

private def HalfBound (e : Bool) (R : ℝ) : Prop :=
  ∀ c d x y, C.ok e c → C.ok e d →
    dist (C.coord e c x) base < R → dist (C.coord e d y) base < R →
      (net p).gap (raw i e c x) (raw i e d y) ≤ dist (C.coord e c x) (C.coord e d y)

private theorem half_bound : ∃ R > 0, ∀ e, C.HalfBound e R := by
  apply uniform_finite (P:=C.HalfBound)
  · exact fun _ _ _ le k c d x y a b h g => k c d x y a b (h.trans_le le) (g.trans_le le)
  intro e
  obtain ⟨R,hR,h⟩ := local_upper p (terminal i e) (C.s e) (C.slot e) (C.sign e)
  rw [terminal_edge] at h
  refine ⟨R,hR,?_⟩
  intro c d x y a b hx hy
  simp only [coord,turn_dist,(collarTurn e).dist_eq] at hx hy ⊢
  exact h c d x y a b hx hy

private theorem on_axis (e c : Bool) (x : Hull) (h : (C.coord e c x).y = 0) :
    ∃ t ∈ Icc 0 (width p i), rim (terminal i e).2 (width p i) t = x := by
  rw [coord,turn_y] at h
  have k : (C.atPort e c x).y = 0 := by
    have aux : ∀ b : Bool, ∀ t : ℝ, signed b t = 0 → t = 0 := by
      intro b t
      cases b <;> simp [signed]
    exact aux e _ h
  have m := (local_y_zero p (terminal i e) (C.s e) c x).mp k
  rwa [terminal_edge] at m

private theorem axis_tie {c d : Bool} {x y : Hull} (hc : C.ok true c) (hd : C.ok false d)
    (eq : C.coord true c x = C.coord false d y) (axis : (C.coord true c x).y = 0) :
    (net p).gap (raw i true c x) (raw i false d y) ≤ 0 := by
  obtain ⟨s,hs,rfl⟩ := C.on_axis true c x axis
  obtain ⟨t,ht,rfl⟩ := C.on_axis false d y (by rw [← eq]; exact axis)
  rw [C.coord_rim true c s hs,C.coord_rim false d t ht] at eq
  have k : signed c (s - C.s true) = -signed d (t - C.s false) := axis_inj eq
  have h := offset_match C.glued hc hd hs ht (eq_neg_iff_add_eq_zero.mp k)
  exact (net p).le (.one (.stitch _ _ _ _ _ h))

private theorem crossing_bound {R : ℝ} (fill : ∀ e, C.HalfCover e R)
    (bound : ∀ e, C.HalfBound e R) (c d : Bool) (x y : Hull)
    (hc : C.ok true c) (hd : C.ok false d)
    (hx : dist (C.coord true c x) base < R) (hy : dist (C.coord false d y) base < R) :
    (net p).gap (raw i true c x) (raw i false d y) ≤
      dist (C.coord true c x) (C.coord false d y) := by
  have up : 0 ≤ (C.coord true c x).y := by
    rw [coord,turn_y]
    exact local_y p _ _ _ _
  have down : (C.coord false d y).y ≤ 0 := by
    rw [coord,turn_y]
    exact neg_nonpos.mpr (local_y p _ _ _ _)
  obtain ⟨r,axis,m⟩ := split_y (C.coord true c x) (C.coord false d y) up down
  have near := m.ball base hx hy
  obtain ⟨a,z,ha,ez⟩ := fill true r near (by simp [axis,signed])
  obtain ⟨b,w,hb,ew⟩ := fill false r near (by simp [axis,signed])
  have t := C.axis_tie ha hb (ez.trans ew.symm) ((congrArg UnitVector.y ez).trans axis)
  have u := bound true c a x z hc ha hx (by rwa [ez])
  have v := bound false b d w y hb hd (by rwa [ew]) hy
  rw [ez] at u
  rw [ew] at v
  calc
    _ ≤ (net p).gap (raw i true c x) (raw i true a z) +
        (net p).gap (raw i true a z) (raw i false d y) := (net p).tri _ _ _
    _ ≤ dist (C.coord true c x) r + (0 + dist r (C.coord false d y)) :=
      add_le_add u (((net p).tri _ (raw i false b w) _).trans (add_le_add t v))
    _ = _ := by rw [zero_add,m.split]

theorem upper_radius : ∃ R > 0, ∀ x y : Raw, C.live (sheet x) → C.live (sheet y) →
    dist (C.dev x) base < R → dist (C.dev y) base < R →
    (net p).gap x y ≤ dist (C.dev x) (C.dev y) := by
  obtain ⟨A,hA,h⟩ := C.half_cover
  obtain ⟨B,hB,k⟩ := C.half_bound
  have fill : ∀ e, C.HalfCover e (min A B) :=
    fun e q hq => h e q (Metric.ball_subset_ball (min_le_left A B) hq)
  have bound : ∀ e, C.HalfBound e (min A B) :=
    fun e c d x y a b u v => k e c d x y a b (lt_min_iff.mp u).2 (lt_min_iff.mp v).2
  refine ⟨min A B,lt_min hA hB,?_⟩
  intro x y hx hy u v
  obtain ⟨e,c,x,rfl,a⟩ := C.live_cases hx
  obtain ⟨f,d,y,rfl,b⟩ := C.live_cases hy
  simp only [dev_raw] at u v ⊢
  cases e <;> cases f
  · exact bound false c d x y a b u v
  · rw [(net p).comm,dist_comm]
    exact C.crossing_bound fill bound d c y x b a v u
  · exact C.crossing_bound fill bound c d x y a b u v
  · exact bound true c d x y a b u v

#print axioms fill_radius
#print axioms upper_radius
end
end Klein.Hexagonal.CuffStar
