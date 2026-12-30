import NPolygon

/-! # The inner side of a boundary polygon
The arcs of a circuit contain no crossing in their interior, and at a vertex no line of
the system enters the corner. A polygon that always turns to one side therefore stays on
that side of each of its lines. The attracting end of its translation is a limit of
vertices, so it lies on the same side, and strictly because consecutive lines cross. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Darts.Strip Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

attribute [local instance] Sheets.grp

/-! ### One step in numbers -/

/-- The values of a linear form at a vertex, along the next edge and along its normal. -/
def Ahead (f g r : ℝ) : Prop := 0 ≤ f ∧ (f = 0 → 0 ≤ g ∧ (g = 0 → 0 < r))

theorem Ahead.step {f g r w c s : ℝ} (A : Ahead f g r) (hw : 0 < w) (hs : 0 < s) (one : c^2+s^2 = 1)
    (free : 0 < f → 0 ≤ cosh w*f+sinh w*g)
    (sector : cosh w*f+sinh w*g = 0 → (sinh w*f+cosh w*g)*(c*(sinh w*f+cosh w*g)+s*r) ≤ 0) :
    Ahead (cosh w*f+sinh w*g) (c*(sinh w*f+cosh w*g)+s*r) (c*r-s*(sinh w*f+cosh w*g)) := by
  have sw : 0 < sinh w := sinh_pos_iff.mpr hw
  have cw := cosh_pos w
  have hyp := cosh_sq_sub_sinh_sq w
  set h := sinh w*f+cosh w*g with hh
  rcases A.1.lt_or_eq with p|p
  · refine ⟨free p,fun z => ?_⟩
    have neg : h < 0 := by
      have : sinh w*h = -f := by rw [hh]; linear_combination cosh w*z-f*hyp
      by_contra! n
      have := mul_nonneg sw.le n
      linarith
    have q := sector z
    have g0 : 0 ≤ c*h+s*r := by
      by_contra! n
      have := mul_pos_of_neg_of_neg neg n
      linarith
    refine ⟨g0,fun e => ?_⟩
    have : s*(c*r-s*h) = -h := by linear_combination c*e-h*one
    by_contra! n
    have := mul_nonneg hs.le (sub_nonneg.mpr (show c*r ≤ s*h by linarith))
    nlinarith
  · obtain ⟨g0,k⟩ := A.2 p.symm
    rcases g0.lt_or_eq with q|q
    · have : 0 < cosh w*f+sinh w*g := by rw [←p]; have := mul_pos sw q; linarith
      exact ⟨this.le,fun z => absurd z this.ne'⟩
    · have r0 := k q.symm
      have z : h = 0 := by rw [hh,←p,←q]; ring
      refine ⟨by rw [←p,←q]; simp,fun _ => ?_⟩
      have : 0 < s*r := mul_pos hs r0
      rw [z]
      exact ⟨by linarith,fun e => by linarith⟩

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} {i j k : ℕ}

/-! ### Times on the three curves -/

/-- Equal up to whole periods. -/
def SameTime (L x y : ℝ) : Prop := ∃ z : ℤ, x = y+z*L

theorem SameTime.symm {L x y : ℝ} (h : SameTime L x y) : SameTime L y x := by
  obtain ⟨z,e⟩ := h
  exact ⟨-z,by rw [e]; push_cast; ring⟩

theorem SameTime.trans {L x y z : ℝ} (h : SameTime L x y) (g : SameTime L y z) : SameTime L x z := by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,f⟩ := g
  exact ⟨u+v,by rw [e,f]; push_cast; ring⟩

theorem SameTime.eq {L x y : ℝ} (hL : 0 < L) (h : SameTime L x y) (hx : x ∈ Set.Ico 0 L) (hy : y ∈ Set.Ico 0 L) : x = y := by
  obtain ⟨z,e⟩ := h
  have a : (z:ℝ) < 1 := by
    by_contra! n
    have := mul_le_mul_of_nonneg_right n hL.le
    linarith [hx.2,hy.1]
  have b : (-1:ℝ) < z := by
    by_contra! n
    have := mul_le_mul_of_nonneg_right n hL.le
    linarith [hx.1,hy.2]
  have : z = 0 := by
    have a' : z < 1 := by exact_mod_cast a
    have b' : -1 < z := by exact_mod_cast b
    omega
  rw [e,this]; simp

theorem reduce_time (n : ℕ) (r : ℝ) : ∃ s ∈ Set.Ico 0 (l n), SameTime (l n) r s ∧ C.path n s = C.path n r := by
  have h := C.positiveLength n
  refine ⟨toIcoMod h 0 r,toIcoMod_mem_Ico' h r,⟨toIcoDiv h 0 r,?_⟩,(C.primitive n).sub_zsmul_eq _⟩
  have := toIcoMod_add_toIcoDiv_zsmul h 0 r
  rw [zsmul_eq_mul] at this
  exact this.symm

theorem simple_time {n : ℕ} (s : C.surface.simple n) {x y : ℝ} (e : C.path n x = C.path n y) : SameTime (l n) x y := by
  obtain ⟨u,hu,a1,b1⟩ := reduce_time (C:=C) n x
  obtain ⟨v,hv,a2,b2⟩ := reduce_time (C:=C) n y
  have : u = v := s hu hv (b1.trans (e.trans b2.symm))
  subst this
  exact a1.trans a2.symm

theorem cross_time {n p : ℕ} (h : C.surface.meet n p = 1) {x y : ℝ} (e : C.path n x = C.path p y) :
    SameTime (l n) x (C.cross n p).1 ∧ SameTime (l p) y (C.cross n p).2 := by
  obtain ⟨u,hu,a1,b1⟩ := reduce_time (C:=C) n x
  obtain ⟨v,hv,a2,b2⟩ := reduce_time (C:=C) p y
  have c := C.center h
  have q : (u,v) ∈ C.toFamily.hits n p := ⟨c.1,hu,hv,b1.trans (e.trans b2.symm)⟩
  rw [C.card] at h
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
  have q1 := C.toFamily.mem.mpr q
  have q2 := C.toFamily.mem.mpr c
  rw [hz,Finset.mem_singleton] at q1 q2
  have : (u,v) = C.cross n p := q1.trans q2.symm
  rw [←this]
  exact ⟨a1,a2⟩

theorem tangent_time {n : ℕ} {x y : ℝ} (h : SameTime (l n) x y) : C.tangent n x = C.tangent n y := by
  obtain ⟨z,rfl⟩ := h
  exact ((periodic_tangent C n).int_mul z) y

variable (m : Marks C i j k)

abbrev car (_ : Marks C i j k) (t : Fin 3) : ℕ := Marks.carrier (i:=i) (j:=j) (k:=k) t

theorem cross_next (t : Fin 3) {x y : ℝ} (e : C.path (car m t) x = C.path (car m (t+1)) y) :
    SameTime (l (car m t)) x (m.interval t).s ∧ SameTime (l (car m (t+1))) y (m.interval (t+1)).r := by
  fin_cases t
  · exact cross_time m.base e
  · exact (cross_time m.apex e.symm).symm
  · exact cross_time m.side e

theorem joint (t : Fin 3) : C.path (car m t) (m.interval t).s = C.path (car m (t+1)) (m.interval (t+1)).r := by
  fin_cases t
  · exact (C.center m.base).2.2.2
  · exact (C.center m.apex).2.2.2.symm
  · exact (C.center m.side).2.2.2

theorem period_pos (t : Fin 3) : 0 < l (car m t) := C.positiveLength _

theorem three_steps : ∀ t : Fin 3, t+1+1+1 = t := by decide
theorem three_cases : ∀ t q : Fin 3, q = t ∨ q = t+1 ∨ q = t+1+1 := by decide

theorem collapse_next (t : Fin 3) (e : (m.interval t).r = (m.interval t).s) : (m.interval (t+1)).r = (m.interval (t+1)).s := by
  have a := joint m t
  have b := joint m (t+1)
  have c := joint m (t+1+1)
  have r : t+1+1+1 = t := three_steps t
  have d : C.path (car m (t+1+1)) (m.interval (t+1+1)).s = C.path (car m (t+1+1+1)) (m.interval t).r := by
    rw [c]; congr 2 <;> rw [r]
  -- all points agree
  have f : C.path (car m (t+1+1)) (m.interval (t+1+1)).s = C.path (car m (t+1)) (m.interval (t+1)).r := by
    rw [d,r,e,a]
  have g := (cross_next m (t+1) f.symm).1
  exact g.eq (period_pos m _) (m.interval _).start (m.interval _).stop

theorem collapse_of (t : Fin 3) (e : (m.interval t).r = (m.interval t).s) : m.collapse = true := by
  have a := collapse_next m t e
  have b := collapse_next m _ a
  have h : ∀ q, (m.interval q).r = (m.interval q).s := by
    intro q
    have := three_cases t q
    rcases this with rfl|rfl|rfl <;> assumption
  exact decide_eq_true ⟨h 0,h 1,h 2⟩

theorem collapsed (h : m.collapse = true) (t : Fin 3) : (m.interval t).r = (m.interval t).s := by
  obtain ⟨u,v,w⟩ := of_decide_eq_true h
  fin_cases t
  · exact u
  · exact v
  · exact w

theorem start_time (x : Arc) : m.atTime x 0 = (m.interval x.1).r := by
  rw [Marks.atTime,Darts.advance]; split <;> simp

theorem end_time (x : Arc) : SameTime (l (car m x.1)) (m.atTime x (m.width x)) (m.interval x.1).s := by
  obtain ⟨t,b⟩ := x
  let u := m.interval t
  rw [Marks.atTime,Marks.widthAt]
  change SameTime _ (Darts.advance u.r (u.width b) (b ^^ m.swap t)) u.s
  have ar : arc (l (car m t)) u.r u.s = u.s-u.r ∨ arc (l (car m t)) u.r u.s = u.s-u.r+l (car m t) := by
    unfold arc; split <;> simp
  cases h : m.swap t with
  | false =>
    cases b
    · rcases ar with q|q
      · exact ⟨0,by simp [Darts.advance,Interval.width,q]⟩
      · exact ⟨1,by simp only [Darts.advance,Interval.width,q]; simp; ring⟩
    · rcases ar with q|q
      · exact ⟨-1,by simp only [Darts.advance,Interval.width,q]; simp; ring⟩
      · exact ⟨0,by simp only [Darts.advance,Interval.width,q]; simp⟩
  | true =>
    have e : u.r = u.s := m.swapped t h
    cases b
    · exact ⟨-1,by simp [Darts.advance,Interval.width,arc,e]⟩
    · exact ⟨0,by simp [Darts.advance,Interval.width,arc,e]⟩

theorem width_bounds (x : Arc) : 0 ≤ m.width x ∧ m.width x ≤ l (car m x.1) := by
  obtain ⟨t,b⟩ := x
  rw [Marks.widthAt]; exact (m.interval t).valid b

/-- The interior of an arc contains no marked time. -/
theorem interior_time (x : Arc) {w : ℝ} (h0 : 0 < w) (h1 : w < m.width x) :
    ¬ SameTime (l (car m x.1)) (m.atTime x w) (m.interval x.1).r ∧ ¬ SameTime (l (car m x.1)) (m.atTime x w) (m.interval x.1).s := by
  have hl := period_pos m x.1
  have bd := (width_bounds m x).2
  have no (d : ℝ) (p : 0 < d) (q : d < l (car m x.1)) (z : ℤ) (e : d = z*l (car m x.1)) : False := by
    have a : (0:ℝ) < z := by
      by_contra! n
      have := mul_nonpos_of_nonpos_of_nonneg n hl.le
      linarith
    have b : (z:ℝ) < 1 := by
      by_contra! n
      have := mul_le_mul_of_nonneg_right n hl.le
      linarith
    have a' : 0 < z := by exact_mod_cast a
    have b' : z < 1 := by exact_mod_cast b
    omega
  constructor
  · rintro ⟨z,e⟩
    rw [Marks.atTime,Darts.advance] at e
    split at e
    · exact no w h0 (by linarith) (-z) (by push_cast; linarith)
    · exact no w h0 (by linarith) z (by linarith)
  · intro h
    obtain ⟨z,e⟩ := (end_time m x).trans h.symm
    rw [Marks.atTime,Marks.atTime,Darts.advance,Darts.advance] at e
    split at e
    · exact no (m.width x-w) (by linarith) (by linarith) (-z) (by push_cast; linarith)
    · exact no (m.width x-w) (by linarith) (by linarith) z (by linarith)

theorem width_pos (h : m.collapse = false) (x : Arc) : 0 < m.width x := by
  obtain ⟨t,b⟩ := x
  have ne : (m.interval t).r ≠ (m.interval t).s := fun e => by
    have := collapse_of m t e
    rw [h] at this; exact Bool.false_ne_true this
  have := both (m.interval t).start (m.interval t).stop ne
  rw [Marks.widthAt,Interval.width]
  cases b
  · exact this.1
  · exact sub_pos.mpr this.2

theorem width_collapsed (h : m.collapse = true) (t : Fin 3) : m.width (t,false) = l (car m t) ∧ m.width (t,true) = 0 := by
  have e := collapsed m h t
  rw [Marks.widthAt,Marks.widthAt]
  simp [Interval.width,arc,e]

/-! ### Turns -/
theorem inner_after (d : Bool) (x : Arc) : (m.after d x).1 = x.1+1 := rfl

theorem turn_pos (d : Bool) (x : Arc) : 0 < Motion.mirrorSign d*Lifted.det (inward m x) (outward m (m.after d x)) := by
  have h : decide (Lifted.det (inward m x) (outward m (m.after d x)) < 0) = d := by
    rw [←(corner_vectors m d x).1,←(corner_vectors m d x).2]; exact m.jump d x
  have ne : Lifted.det (inward m x) (outward m (m.after d x)) ≠ 0 := by
    rw [←(corner_vectors m d x).1,←(corner_vectors m d x).2]
    have := (m.crossing x.1).nonparallel
    unfold Lifted.det at this ⊢
    intro e
    apply this
    revert e
    cases m.backwards x <;> cases m.backwards (m.after d x) <;> simp only [reverseDir,if_true,if_false,Bool.false_eq_true,Prod.fst_neg,Prod.snd_neg] <;> intro e <;> linarith
  cases d
  · have := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h)) ne.symm
    simpa [Motion.mirrorSign] using this
  · have := of_decide_eq_true h
    simp only [Motion.mirrorSign,if_true]; linarith

/-! ### The lifted polygon -/
variable (J : Frames a)

/-- The deck element that carries the frame at the start of an arc to time `w` on it. -/
def partStep (m : Marks C i j k) (a : Anchored D) (x : Arc) (w : ℝ) : D.Γ :=
  (a.coding.sheet (car m x.1) (m.interval x.1).r)⁻¹*a.coding.sheet (car m x.1) (m.atTime x w)

/-- The direction of travel at time `w` on an arc. -/
def heading' (x : Arc) (w : ℝ) : V := reverseDir (C.tangent (car m x.1) (m.atTime x w)) (m.backwards x)

/-- The frame at time `w` on the arc `t`. -/
def edgeFrame (x : ℕ → Arc) (t : ℕ) (w : ℝ) : Motion :=
  (J.T (along m a x t*partStep m a (x t) w)).comp (J.F (m.pathAt (x t) w))

theorem edge_point (x : ℕ → Arc) (t : ℕ) (w : ℝ) :
    (edgeFrame m J x t w).L Lifted.base = Darts.Project.flow ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) w ∧
    (edgeFrame m J x t w).L (0,heading' m (x t) w) = velocity ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) w := by
  have z := start_time m (x t)
  have h (q : Space) : (edgeFrame m J x t w).L q =
      (vertexFrame m J x t).L (J.change (m.pathAt (x t) 0) (partStep m a (x t) w) (m.pathAt (x t) w) q) := by
    change (J.T (along m a x t*partStep m a (x t) w)).L _ = (J.T (along m a x t)).L ((J.F _).L _)
    rw [J.eq,←J.mul]; rfl
  have p0 : m.pathAt (x t) 0 = C.path (car m (x t).1) (m.interval (x t).1).r := by rw [Marks.pathAt,z]
  have base := J.carryBase (car m (x t).1) (m.interval (x t).1).r (m.atTime (x t) w) (m.backwards (x t)) w rfl
  have dir := (J.carry (car m (x t).1) (m.interval (x t).1).r (m.atTime (x t) w) (m.backwards (x t)) w rfl).1
  constructor
  · rw [h,p0]
    have : J.change (C.path (car m (x t).1) (m.interval (x t).1).r) (partStep m a (x t) w) (m.pathAt (x t) w) Lifted.base =
      cosh w • Lifted.base+sinh w • ((0,outward m (x t)) : Space) := by
      refine Eq.trans base ?_
      ext <;> simp [Lifted.base,outward]
    rw [this,map_add,map_smul,map_smul]; rfl
  · rw [h,p0]
    have : J.change (C.path (car m (x t).1) (m.interval (x t).1).r) (partStep m a (x t) w) (m.pathAt (x t) w) (0,heading' m (x t) w) =
      cosh w • ((0,outward m (x t)) : Space)+sinh w • Lifted.base := by
      refine Eq.trans dir ?_
      ext <;> simp [Lifted.base,outward]
    rw [this,map_add,map_smul,map_smul]; rfl

theorem edge_normal (d : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after d (x t)) (t : ℕ) :
    (vertexFrame m J x (t+1)).L (upright (inward m (x t))) = (vertexFrame m J x t).L (upright (outward m (x t))) := by
  have p : m.pathAt (x t) (m.width (x t)) = m.pathAt (x (t+1)) 0 := by rw [next]; exact m.consecutive d (x t)
  change (J.T (along m a x t*arcStep m a (x t))).L _ = (J.T (along m a x t)).L ((J.F _).L _)
  rw [←(arc_carry m J (x t)).2,J.eq,←J.mul,p]; rfl

theorem edgeFrame_zero (x : ℕ → Arc) (t : ℕ) (q : Space) : (edgeFrame m J x t 0).L q = (vertexFrame m J x t).L q := by
  have : partStep m a (x t) 0 = 1 := by rw [partStep,start_time]; exact inv_mul_cancel (G:=D.Γ) _
  change (J.T (along m a x t*partStep m a (x t) 0)).L _ = _
  rw [this]
  exact congrArg (fun g : D.Γ => (J.T g).L ((J.F (m.pathAt (x t) 0)).L q)) (mul_one (M:=D.Γ) _)

theorem heading_zero (x : Arc) : heading' m x 0 = outward m x := by rw [heading',start_time]; rfl

/-- The signed distance form of the line through the edge `t`. -/
def sideOf (side : Bool) (x : ℕ → Arc) (t : ℕ) (p : Space) : ℝ :=
  Motion.mirrorSign side*det3 ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) p

theorem sideOf_add (side : Bool) (x : ℕ → Arc) (t : ℕ) (r s : ℝ) (p q : Space) :
    sideOf m J side x t (r • p+s • q) = r*sideOf m J side x t p+s*sideOf m J side x t q := by
  simp only [sideOf,det3,Lifted.det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem det3_flow (p u q : Space) (y : ℝ) : det3 (Darts.Project.flow p u y) (velocity p u y) q = det3 p u q := by
  simp only [det3,Lifted.det,velocity,Darts.Project.flow,Darts.Project.span,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (p.1*(u.2.1*q.2.2-u.2.2*q.2.1)-u.1*(p.2.1*q.2.2-p.2.2*q.2.1)+q.1*(p.2.1*u.2.2-p.2.2*u.2.1))*cosh_sq_sub_sinh_sq y

/-- A point on the line of an edge is reached by following the line. -/
theorem on_line (M : Motion) {u : V} (hu : Lifted.unit u) {q : Space} (hq : upper q)
    (e : det3 (M.L Lifted.base) (M.L (0,u)) q = 0) : ∃ y, q = Darts.Project.flow (M.L Lifted.base) (M.L (0,u)) y := by
  obtain ⟨q',rfl⟩ := M.L.surjective q
  rw [M.volume] at e
  have hq' := (M.time _).mp hq
  have hu' : u.1*u.1+u.2*u.2 = 1 := hu
  have e' : u.1*q'.2.2-u.2*q'.2.1 = 0 := by simpa [det3,Lifted.det,Lifted.base] using e
  set s := u.1*q'.2.1+u.2*q'.2.2 with hs
  have a1 : q'.2.1 = s*u.1 := by rw [hs]; linear_combination -q'.2.1*hu'-u.2*e'
  have a2 : q'.2.2 = s*u.2 := by rw [hs]; linear_combination -q'.2.2*hu'+u.1*e'
  have n := hq'.1
  simp only [lor,Lifted.dot,a1,a2] at n
  have n' : q'.1^2 = 1+s^2 := by linear_combination n+s^2*hu'
  refine ⟨arsinh s,?_⟩
  have c : cosh (arsinh s) = q'.1 := by
    rw [cosh_arsinh,←n',sqrt_sq hq'.2.le]
  have : q' = cosh (arsinh s) • Lifted.base+sinh (arsinh s) • ((0,u) : Space) := by
    rw [c,sinh_arsinh]
    ext <;> simp [Lifted.base,a1,a2]
  conv_lhs => rw [this,map_add,map_smul,map_smul]
  rfl

/-- Where the line of the edge `t` meets the edge `s`, the curves meet on the surface,
and the form of the line is read from its direction there. -/
theorem meeting (side : Bool) (x : ℕ → Arc) (t s : ℕ) (w : ℝ)
    (e : sideOf m J side x t ((edgeFrame m J x s w).L Lifted.base) = 0) :
    ∃ y, C.path (car m (x t).1) (m.atTime (x t) y) = m.pathAt (x s) w ∧
      ∀ d : V, sideOf m J side x t ((edgeFrame m J x s w).L (0,d)) = Motion.mirrorSign side*Lifted.det (heading' m (x t) y) d := by
  have ms : Motion.mirrorSign side ≠ 0 := by cases side <;> simp [Motion.mirrorSign]
  have e' := (mul_eq_zero.mp e).resolve_left ms
  have up (t w) : upper ((edgeFrame m J x t w).L Lifted.base) := ((edgeFrame m J x t w).time _).mpr baseOk
  obtain ⟨y,hy⟩ := on_line (vertexFrame m J x t) (outward_unit m (x t)) (up s w) e'
  obtain ⟨p1,p2⟩ := edge_point m J x t y
  rw [←p1] at hy
  have read (t w) : C.proj a.origin ((edgeFrame m J x t w).L Lifted.base) = m.pathAt (x t) w := by
    change C.proj a.origin ((J.T _).L ((J.F _).L _)) = _
    rw [J.over _ _ (((J.F _).time _).mpr baseOk),J.down _ _ baseOk]; exact a.center _
  have pt : m.pathAt (x t) y = m.pathAt (x s) w := by rw [←read t y,←read s w,hy]
  refine ⟨y,pt,fun d => ?_⟩
  have g : along m a x t*partStep m a (x t) y = along m a x s*partStep m a (x s) w := by
    apply a.identify.injective
    apply a.free _ (((J.F (m.pathAt (x t) y)).time _).mpr baseOk)
    change C.act a.origin (a.identify _) _ = C.act a.origin (a.identify _) _
    rw [←J.act,←J.act]
    have hy' : (J.T (along m a x s*partStep m a (x s) w)).L ((J.F (m.pathAt (x s) w)).L Lifted.base) =
      (J.T (along m a x t*partStep m a (x t) y)).L ((J.F (m.pathAt (x t) y)).L Lifted.base) := hy
    rw [←hy',pt]
  have fr (q : Space) : (edgeFrame m J x s w).L q = (edgeFrame m J x t y).L q := by
    change (J.T _).L ((J.F _).L q) = (J.T _).L ((J.F _).L q)
    rw [g,pt]
  rw [sideOf,←det3_flow _ _ _ y,←p1,←p2,fr,(edgeFrame m J x t y).volume]
  simp [det3,Lifted.det,Lifted.base]

/-! ### No crossing inside an edge, no line inside a corner -/

theorem reverse_same (n : ℕ) {r t : ℝ} (h : SameTime (l n) r t) (b c : Bool) :
    Lifted.det (reverseDir (C.tangent n r) b) (reverseDir (C.tangent n t) c) = 0 := by
  rw [tangent_time h]
  cases b <;> cases c <;> simp [reverseDir,Lifted.det] <;> ring

theorem side_flow (side : Bool) (x : ℕ → Arc) (t s : ℕ) (w : ℝ) :
    sideOf m J side x t ((edgeFrame m J x s w).L Lifted.base) =
      cosh w*sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)+sinh w*sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s))) ∧
    sideOf m J side x t ((edgeFrame m J x s w).L (0,heading' m (x s) w)) =
      sinh w*sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)+cosh w*sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s))) := by
  obtain ⟨p,q⟩ := edge_point m J x s w
  rw [p,q]
  refine ⟨sideOf_add _ _ _ _ _ _ _ _ _,(sideOf_add _ _ _ _ _ _ _ _ _).trans (add_comm _ _)⟩

variable (simple : ∀ t, C.surface.simple (car m t))
include simple

theorem no_crossing (side : Bool) (x : ℕ → Arc) (t s : ℕ)
    (pos : 0 < sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)) :
    0 ≤ cosh (m.width (x s))*sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)+
      sinh (m.width (x s))*sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s))) := by
  set f := sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)
  set g := sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s)))
  by_contra! neg
  have w0 := (width_bounds m (x s)).1
  have co : ContinuousOn (fun w : ℝ => cosh w*f+sinh w*g) (Set.Icc 0 (m.width (x s))) := by fun_prop
  obtain ⟨w,hw,e⟩ := intermediate_value_Icc' w0 co (show (0:ℝ) ∈ _ from ⟨neg.le,by simpa using pos.le⟩)
  dsimp only at e
  have h0 : 0 < w := by
    refine lt_of_le_of_ne hw.1 fun z => ?_
    rw [←z] at e; simp at e; exact pos.ne' e
  have h1 : w < m.width (x s) := by
    refine lt_of_le_of_ne hw.2 fun z => ?_
    rw [z] at e; exact neg.ne e
  obtain ⟨p,q⟩ := side_flow m J side x t s w
  obtain ⟨y,pt,rd⟩ := meeting m J side x t s w (p.trans e)
  obtain ⟨no1,no2⟩ := interior_time m (x s) h0 h1
  have pt' : C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m (x s).1) (m.atTime (x s) w) := pt
  rcases three_cases (x s).1 (x t).1 with c|c|c
  · have z : sideOf m J side x t ((edgeFrame m J x s w).L (0,heading' m (x s) w)) = 0 := by
      rw [rd,heading',heading',c]
      rw [c] at pt'
      rw [reverse_same _ (simple_time (simple _) pt') _ _,mul_zero]
    rw [q] at z
    have hyp := cosh_sq_sub_sinh_sq w
    have : f = 0 := by linear_combination cosh w*e-sinh w*z-f*hyp
    exact pos.ne' this
  · rw [c] at pt'
    exact no2 (cross_next m (x s).1 pt'.symm).1
  · have c' : (x s).1 = (x t).1+1 := by rw [c]; exact (three_steps _).symm
    have : ∀ u : Fin 3, u = (x t).1+1 → ∀ r, C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m u) r → SameTime (l (car m u)) r (m.interval u).r := by
      rintro u rfl r z; exact (cross_next m (x t).1 z).2
    exact no1 (this _ c' _ pt')

omit simple in
/-- At a vertex the line of the edge `t` has the direction of one of the three curves
at a marked time. -/
theorem at_vertex (side : Bool) (x : ℕ → Arc) (t s : ℕ)
    (e : sideOf m J side x t ((vertexFrame m J x s).L Lifted.base) = 0) :
    ∃ y, C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m (x s).1) (m.interval (x s).1).r ∧
      ∀ d : V, sideOf m J side x t ((vertexFrame m J x s).L (0,d)) = Motion.mirrorSign side*Lifted.det (heading' m (x t) y) d := by
  rw [←edgeFrame_zero] at e
  obtain ⟨y,p,q⟩ := meeting m J side x t s 0 e
  refine ⟨y,?_,fun d => ?_⟩
  · rw [p,Marks.pathAt,start_time]
  · rw [←edgeFrame_zero]; exact q d

/-- One step along the polygon. -/
theorem ahead_step (side : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after side (x t)) (t s s' : ℕ)
    (same : ∀ q, (vertexFrame m J x s').L q = (vertexFrame m J x (s+1)).L q) (long : 0 < m.width (x s))
    (turn : 0 < Motion.mirrorSign side*Lifted.det (inward m (x s)) (outward m (x s')))
    (sector : sideOf m J side x t ((vertexFrame m J x s').L Lifted.base) = 0 →
      sideOf m J side x t ((vertexFrame m J x s').L (0,inward m (x s)))*sideOf m J side x t ((vertexFrame m J x s').L (0,outward m (x s'))) ≤ 0)
    (A : Ahead (sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)) (sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s))))
      (Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x s).L (upright (outward m (x s)))))) :
    Ahead (sideOf m J side x t ((vertexFrame m J x s').L Lifted.base)) (sideOf m J side x t ((vertexFrame m J x s').L (0,outward m (x s'))))
      (Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x s').L (upright (outward m (x s'))))) := by
  have ms : Motion.mirrorSign side*Motion.mirrorSign side = 1 := by cases side <;> simp [Motion.mirrorSign]
  have hi : (inward m (x s)).1*(inward m (x s)).1+(inward m (x s)).2*(inward m (x s)).2 = 1 := inward_unit m (x s)
  have ho : (outward m (x s')).1*(outward m (x s')).1+(outward m (x s')).2*(outward m (x s')).2 = 1 := outward_unit m (x s')
  obtain ⟨e1,e2⟩ := edge m J side x next s
  have e3 := edge_normal m J side x next s
  rw [←same] at e1 e2 e3
  set f := sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)
  set g := sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s)))
  have b1 : sideOf m J side x t ((vertexFrame m J x s').L Lifted.base) = cosh (m.width (x s))*f+sinh (m.width (x s))*g := by
    rw [e1]; exact sideOf_add _ _ _ _ _ _ _ _ _
  have b2 : sideOf m J side x t ((vertexFrame m J x s').L (0,inward m (x s))) = sinh (m.width (x s))*f+cosh (m.width (x s))*g := by
    rw [e2]; exact (sideOf_add _ _ _ _ _ _ _ _ _).trans (add_comm _ _)
  set u := inward m (x s)
  set v := outward m (x s')
  have o1 : ((0,v) : Space) = Lifted.dot u v • ((0,u) : Space)+Lifted.det u v • upright u := by
    ext
    · simp [upright]
    · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; linear_combination -v.1*hi
    · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; linear_combination -v.2*hi
  have o2 : upright v = (-Lifted.det u v) • ((0,u) : Space)+Lifted.dot u v • upright u := by
    ext
    · simp [upright]
    · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; linear_combination v.2*hi
    · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.smul_snd,smul_eq_mul]; linear_combination -v.1*hi
  set r := Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x s).L (upright (outward m (x s)))) with hr
  have r' : sideOf m J side x t ((vertexFrame m J x s').L (upright u)) = Motion.mirrorSign side*r := by
    rw [e3,hr,←mul_assoc,ms,one_mul]
  have g' : sideOf m J side x t ((vertexFrame m J x s').L (0,v)) =
      Lifted.dot u v*(sinh (m.width (x s))*f+cosh (m.width (x s))*g)+Motion.mirrorSign side*Lifted.det u v*r := by
    rw [o1,map_add,map_smul,map_smul,sideOf_add,b2,r']; ring
  have n' : Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x s').L (upright v)) =
      Lifted.dot u v*r-Motion.mirrorSign side*Lifted.det u v*(sinh (m.width (x s))*f+cosh (m.width (x s))*g) := by
    rw [o2,map_add,map_smul,map_smul,sideOf_add,b2,r']; linear_combination Lifted.dot u v*r*ms
  rw [b1,b2,g'] at sector
  rw [b1,g',n']
  refine A.step long turn ?_ (fun p => no_crossing m J simple side x t s p) sector
  have : (Lifted.dot u v)^2+(Lifted.det u v)^2 = 1 := by
    have : (Lifted.dot u v)^2+(Lifted.det u v)^2 = (u.1*u.1+u.2*u.2)*(v.1*v.1+v.2*v.2) := by unfold Lifted.dot Lifted.det; ring
    rw [this,hi,ho,one_mul]
  linear_combination this+(Lifted.det u v)^2*ms

omit simple in
theorem ahead_start (side : Bool) (x : ℕ → Arc) (t : ℕ) :
    sideOf m J side x t ((vertexFrame m J x t).L Lifted.base) = 0 ∧ sideOf m J side x t ((vertexFrame m J x t).L (0,outward m (x t))) = 0 ∧
    Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x t).L (upright (outward m (x t)))) = 1 := by
  have ms : Motion.mirrorSign side*Motion.mirrorSign side = 1 := by cases side <;> simp [Motion.mirrorSign]
  have ho : (outward m (x t)).1*(outward m (x t)).1+(outward m (x t)).2*(outward m (x t)).2 = 1 := outward_unit m (x t)
  refine ⟨?_,?_,?_⟩
  · rw [sideOf,Motion.volume]; simp [det3,Lifted.det,Lifted.base]
  · rw [sideOf,Motion.volume]; simp only [det3,Lifted.det,Lifted.base]; ring
  · rw [sideOf,Motion.volume]; simp only [det3,Lifted.det,Lifted.base,upright]
    linear_combination ms+Motion.mirrorSign side*Motion.mirrorSign side*ho

omit simple in
theorem edge_end (d : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after d (x t)) (t : ℕ) (q : Space) :
    (vertexFrame m J x (t+1)).L q = (edgeFrame m J x t (m.width (x t))).L q := by
  have p : m.pathAt (x t) (m.width (x t)) = m.pathAt (x (t+1)) 0 := by rw [next]; exact m.consecutive d (x t)
  change (J.T (along m a x t*arcStep m a (x t))).L _ = (J.T _).L ((J.F _).L _)
  rw [p]; rfl

omit simple in
/-- The form of an edge read at its end. -/
theorem side_end (side : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after side (x t)) (t : ℕ) (p : Space) :
    sideOf m J side x t ((vertexFrame m J x (t+1)).L p) = Motion.mirrorSign side*det3 Lifted.base (0,inward m (x t)) p := by
  obtain ⟨e1,e2⟩ := edge m J side x next t
  rw [sideOf,←det3_flow _ _ _ (m.width (x t)),←e1,←e2,Motion.volume]

/-! ### Three curves through one point -/

/-- The direction of a curve at the common point, for the orientation in which the small
triangle is a face. -/
def commonDir (q : Fin 3) : V := reverseDir (C.tangent (car m q) (m.interval q).r) (m.swap q)

omit simple in
theorem collapsed_after (h : m.collapse = true) (d : Bool) (q : Fin 3) (b : Bool) : m.after d (q,b) = (q+1,b ^^ m.faceDir ^^ d) := by
  have : e m.code q = m.faceDir := by
    rw [Marks.code,h]; fin_cases q <;> rfl
  change (q+1,b ^^ e m.code q ^^ d) = _
  rw [this]

omit simple in
theorem common_dirs (h : m.collapse = true) (q : Fin 3) : outward m (q,false) = commonDir m q ∧ inward m (q,false) = commonDir m q := by
  have b : m.backwards (q,false) = m.swap q := Bool.false_xor _
  constructor
  · rw [outward,b]; rfl
  · rw [inward,b,commonDir,collapsed m h q]

omit simple in
theorem common_cycle (h : m.collapse = true) (q : Fin 3) :
    0 < Motion.mirrorSign m.faceDir*Lifted.det (commonDir m q) (commonDir m (q+1)) := by
  have := turn_pos m m.faceDir (q,false)
  rwa [collapsed_after m h,Bool.false_xor,Bool.xor_self,(common_dirs m h q).2,(common_dirs m h (q+1)).1] at this

omit simple in
theorem common_product (h : m.collapse = true) (q u v : Fin 3) (ne : u ≠ v) :
    Lifted.det (commonDir m q) (commonDir m u)*Lifted.det (commonDir m q) (commonDir m v) ≤ 0 := by
  have ms : Motion.mirrorSign m.faceDir*Motion.mirrorSign m.faceDir = 1 := by cases m.faceDir <;> simp [Motion.mirrorSign]
  have zero : Lifted.det (commonDir m q) (commonDir m q) = 0 := by simp only [Lifted.det]; ring
  have a1 := common_cycle m h q
  have a2 := common_cycle m h (q+1+1)
  rw [three_steps] at a2
  have a3 : 0 < Motion.mirrorSign m.faceDir*-Lifted.det (commonDir m q) (commonDir m (q+1+1)) := by
    refine a2.trans_eq ?_; simp only [Lifted.det]; ring
  have key : Lifted.det (commonDir m q) (commonDir m (q+1))*Lifted.det (commonDir m q) (commonDir m (q+1+1)) ≤ 0 := by
    have := mul_pos a1 a3
    have r : Lifted.det (commonDir m q) (commonDir m (q+1))*Lifted.det (commonDir m q) (commonDir m (q+1+1)) =
      -((Motion.mirrorSign m.faceDir*Lifted.det (commonDir m q) (commonDir m (q+1)))*(Motion.mirrorSign m.faceDir*-Lifted.det (commonDir m q) (commonDir m (q+1+1)))) := by
      linear_combination -(Lifted.det (commonDir m q) (commonDir m (q+1))*Lifted.det (commonDir m q) (commonDir m (q+1+1)))*ms
    rw [r]; linarith
  rcases three_cases q u with hu|hu|hu <;> rcases three_cases q v with hv|hv|hv <;> rw [hu,hv]
  all_goals first
    | exact absurd (hu.trans hv.symm) ne
    | (rw [zero,zero_mul])
    | (rw [zero,mul_zero])
    | exact key
    | (rw [mul_comm]; exact key)

theorem collapsed_sector (h : m.collapse = true) (side : Bool) (x : ℕ → Arc) (t s : ℕ) (u v : Fin 3) (ne : u ≠ v)
    (e : sideOf m J side x t ((vertexFrame m J x s).L Lifted.base) = 0) :
    sideOf m J side x t ((vertexFrame m J x s).L (0,commonDir m u))*sideOf m J side x t ((vertexFrame m J x s).L (0,commonDir m v)) ≤ 0 := by
  obtain ⟨y,p,rd⟩ := at_vertex m J side x t s e
  have ti : SameTime (l (car m (x t).1)) (m.atTime (x t) y) (m.interval (x t).1).r := by
    rcases three_cases (x s).1 (x t).1 with c|c|c
    · have : ∀ q : Fin 3, q = (x t).1 → C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m q) (m.interval q).r → SameTime (l (car m (x t).1)) (m.atTime (x t) y) (m.interval (x t).1).r := by
        rintro q rfl z; exact simple_time (simple _) z
      exact this _ c.symm p
    · have : ∀ q : Fin 3, q = (x s).1+1 → ∀ r, C.path (car m q) r = C.path (car m (x s).1) (m.interval (x s).1).r → SameTime (l (car m q)) r (m.interval q).r := by
        rintro q rfl r z; exact (cross_next m _ z.symm).2
      exact this _ c _ p
    · have c' : (x s).1 = (x t).1+1 := by rw [c]; exact (three_steps _).symm
      rw [collapsed m h]
      have : ∀ q : Fin 3, q = (x t).1+1 → C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m q) (m.interval q).r → SameTime (l (car m (x t).1)) (m.atTime (x t) y) (m.interval (x t).1).s := by
        rintro q rfl z; exact (cross_next m _ z).1
      exact this _ c' p
  have dir : ∃ c : ℝ, c*c = 1 ∧ ∀ d, Lifted.det (heading' m (x t) y) d = c*Lifted.det (commonDir m (x t).1) d := by
    rw [heading',commonDir,tangent_time ti]
    cases m.backwards (x t) <;> cases m.swap (x t).1
    · exact ⟨1,by norm_num,fun d => by simp [reverseDir]⟩
    · exact ⟨-1,by norm_num,fun d => by simp [reverseDir,Lifted.det]; ring⟩
    · exact ⟨-1,by norm_num,fun d => by simp [reverseDir,Lifted.det]; ring⟩
    · exact ⟨1,by norm_num,fun d => by simp [reverseDir]⟩
  obtain ⟨c,cc,hc⟩ := dir
  have ms : Motion.mirrorSign side*Motion.mirrorSign side = 1 := by cases side <;> simp [Motion.mirrorSign]
  rw [rd,rd,hc,hc]
  refine le_of_eq_of_le ?_ (common_product m h (x t).1 u v ne)
  linear_combination (c*c*(Lifted.det (commonDir m (x t).1) (commonDir m u)*Lifted.det (commonDir m (x t).1) (commonDir m v)))*ms+(Lifted.det (commonDir m (x t).1) (commonDir m u)*Lifted.det (commonDir m (x t).1) (commonDir m v))*cc

/-! ### The vertices stay on the inner side -/

theorem generic_side (h : m.collapse = false) (side : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after side (x t)) (t s : ℕ) (le : t ≤ s) :
    0 ≤ sideOf m J side x t ((vertexFrame m J x s).L Lifted.base) := by
  suffices A : Ahead (sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)) (sideOf m J side x t ((vertexFrame m J x s).L (0,outward m (x s))))
      (Motion.mirrorSign side*sideOf m J side x t ((vertexFrame m J x s).L (upright (outward m (x s))))) from A.1
  induction s, le using Nat.le_induction with
  | base =>
    obtain ⟨p,q,r⟩ := ahead_start m J side x t
    rw [p,q,r]; exact ⟨le_rfl,fun _ => ⟨le_rfl,fun _ => one_pos⟩⟩
  | succ s le A =>
    refine ahead_step m J simple side x next t s (s+1) (fun _ => rfl) (width_pos m h _) (by rw [next]; exact turn_pos m side _) (fun e => ?_) A
    obtain ⟨y,p,rd⟩ := at_vertex m J side x t (s+1) e
    have c1 : (x (s+1)).1 = (x s).1+1 := by rw [next]; rfl
    have p' : C.path (car m (x t).1) (m.atTime (x t) y) = C.path (car m ((x s).1+1)) (m.interval ((x s).1+1)).r := by
      rw [p]; exact congrArg (fun q : Fin 3 => C.path (car m q) (m.interval q).r) c1
    rw [rd,rd]
    rcases three_cases (x s).1 (x t).1 with c|c|c
    · have : Lifted.det (heading' m (x t) y) (inward m (x s)) = 0 := by
        rw [heading',inward]
        have : ∀ q : Fin 3, q = (x s).1 → ∀ r, C.path (car m q) r = C.path (car m ((x s).1+1)) (m.interval ((x s).1+1)).r → ∀ b c,
            Lifted.det (reverseDir (C.tangent (car m q) r) b) (reverseDir (C.tangent (car m (x s).1) (m.interval (x s).1).s) c) = 0 := by
          rintro q rfl r z b c; exact reverse_same _ (cross_next m _ z).1 _ _
        exact this _ c _ p' _ _
      rw [this]; simp
    · have : Lifted.det (heading' m (x t) y) (outward m (x (s+1))) = 0 := by
        rw [heading',outward]
        have : ∀ q u : Fin 3, u = q → ∀ r, C.path (car m q) r = C.path (car m u) (m.interval u).r → ∀ b c,
            Lifted.det (reverseDir (C.tangent (car m q) r) b) (reverseDir (C.tangent (car m u) (m.interval u).r) c) = 0 := by
          rintro q u rfl r z b c; exact reverse_same _ (simple_time (simple _) z) _ _
        exact this _ _ (c1.trans c.symm) _ p _ _
      rw [this]; simp
    · exfalso
      have : ∀ q : Fin 3, q = (x s).1+1+1 → ∀ r, C.path (car m q) r = C.path (car m ((x s).1+1)) (m.interval ((x s).1+1)).r → False := by
        rintro q rfl r z
        have := (cross_next m ((x s).1+1) z.symm).1
        have := collapse_of m _ (this.eq (period_pos m _) (m.interval _).start (m.interval _).stop)
        rw [h] at this; exact Bool.false_ne_true this
      exact this _ c _ p'

theorem collapsed_short (h : m.collapse = true) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after m.faceDir (x t)) (first : (x 0).2 = false) (t s : ℕ) (le : t ≤ s) :
    0 ≤ sideOf m J m.faceDir x t ((vertexFrame m J x s).L Lifted.base) := by
  have bit (n : ℕ) : x n = ((x n).1,false) := by
    induction n with
    | zero => exact Prod.ext rfl first
    | succ n ih =>
      refine Prod.ext rfl ?_
      rw [next,ih,collapsed_after m h]; simp
  suffices A : Ahead (sideOf m J m.faceDir x t ((vertexFrame m J x s).L Lifted.base)) (sideOf m J m.faceDir x t ((vertexFrame m J x s).L (0,outward m (x s))))
      (Motion.mirrorSign m.faceDir*sideOf m J m.faceDir x t ((vertexFrame m J x s).L (upright (outward m (x s))))) from A.1
  induction s, le using Nat.le_induction with
  | base =>
    obtain ⟨p,q,r⟩ := ahead_start m J m.faceDir x t
    rw [p,q,r]; exact ⟨le_rfl,fun _ => ⟨le_rfl,fun _ => one_pos⟩⟩
  | succ s le A =>
    refine ahead_step m J simple m.faceDir x next t s (s+1) (fun _ => rfl) ?_ (by rw [next]; exact turn_pos m _ _) (fun e => ?_) A
    · rw [bit s,(width_collapsed m h _).1]; exact period_pos m _
    · rw [bit s,bit (s+1),(common_dirs m h _).1,(common_dirs m h _).2]
      refine collapsed_sector m J simple h _ x t (s+1) _ _ ?_ e
      have c1 : (x (s+1)).1 = (x s).1+1 := by rw [next]; rfl
      rw [c1]; have : ∀ q : Fin 3, q ≠ q+1 := by decide
      exact this _

theorem collapsed_long (h : m.collapse = true) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after (!m.faceDir) (x t)) (first : (x 0).2 = false) (t s : ℕ) (le : t ≤ s) :
    0 ≤ sideOf m J (!m.faceDir) x t ((vertexFrame m J x s).L Lifted.base) := by
  have flip (n : ℕ) : (x (n+1)).2 = !(x n).2 := by
    rw [next,show x n = ((x n).1,(x n).2) from rfl,collapsed_after m h]
    cases (x n).2 <;> cases m.faceDir <;> rfl
  have fst (n : ℕ) : (x (n+1)).1 = (x n).1+1 := by rw [next]; rfl
  have even (n : ℕ) : (x (2*n)).2 = false := by
    induction n with
    | zero => exact first
    | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by ring,flip,flip,ih]; rfl
  have zero (n : ℕ) (b : (x n).2 = true) (q : Space) : (vertexFrame m J x (n+1)).L q = (vertexFrame m J x n).L q := by
    have w : m.width (x n) = 0 := by
      rw [show x n = ((x n).1,true) from Prod.ext rfl b]; exact (width_collapsed m h _).2
    rw [edge_end m J _ x next,w,edgeFrame_zero]
  let A (s : ℕ) : Prop := Ahead (sideOf m J (!m.faceDir) x t ((vertexFrame m J x s).L Lifted.base)) (sideOf m J (!m.faceDir) x t ((vertexFrame m J x s).L (0,outward m (x s))))
      (Motion.mirrorSign (!m.faceDir)*sideOf m J (!m.faceDir) x t ((vertexFrame m J x s).L (upright (outward m (x s)))))
  have step (s : ℕ) (b : (x s).2 = false) (H : A s) : A (s+2) := by
    have bs : x s = ((x s).1,false) := Prod.ext rfl b
    have b1 : (x (s+1)).2 = true := by rw [flip,b]; rfl
    have bt : x (s+2) = ((x s).1+1+1,false) := Prod.ext (by rw [fst (s+1),fst s]) (by rw [flip (s+1),b1]; rfl)
    refine ahead_step m J simple (!m.faceDir) x next t s (s+2) (zero (s+1) b1) ?_ ?_ (fun e => ?_) H
    · rw [bs,(width_collapsed m h _).1]; exact period_pos m _
    · rw [bs,bt,(common_dirs m h _).1,(common_dirs m h _).2]
      have a2 := common_cycle m h ((x s).1+1+1)
      rw [three_steps] at a2
      refine a2.trans_eq ?_
      cases m.faceDir <;> simp [Motion.mirrorSign,Lifted.det] <;> ring
    · rw [bs,bt,(common_dirs m h _).1,(common_dirs m h _).2]
      refine collapsed_sector m J simple h _ x t (s+2) _ _ ?_ e
      have : ∀ q : Fin 3, q ≠ q+1+1 := by decide
      exact this _
  have start : ∃ s0, t ≤ s0 ∧ s0 ≤ t+1 ∧ (x s0).2 = false ∧ A s0 := by
    cases b : (x t).2 with
    | false =>
      obtain ⟨p,q,r⟩ := ahead_start m J (!m.faceDir) x t
      refine ⟨t,le_rfl,by omega,b,?_⟩
      change Ahead _ _ _
      rw [p,q,r]; exact ⟨le_rfl,fun _ => ⟨le_rfl,fun _ => one_pos⟩⟩
    | true =>
      refine ⟨t+1,by omega,le_rfl,by rw [flip,b]; rfl,?_⟩
      have u : sideOf m J (!m.faceDir) x t ((vertexFrame m J x (t+1)).L Lifted.base) = 0 := by
        rw [side_end m J _ x next]; simp [det3,Lifted.det,Lifted.base]
      have v : 0 < sideOf m J (!m.faceDir) x t ((vertexFrame m J x (t+1)).L (0,outward m (x (t+1)))) := by
        rw [side_end m J _ x next,next]
        refine (turn_pos m (!m.faceDir) (x t)).trans_eq ?_
        simp [det3,Lifted.det,Lifted.base]
      exact ⟨u.ge,fun _ => ⟨v.le,fun e => absurd e v.ne'⟩⟩
  obtain ⟨s0,l0,l1,b0,a0⟩ := start
  have run (n : ℕ) : (x (s0+2*n)).2 = false ∧ A (s0+2*n) := by
    induction n with
    | zero => exact ⟨b0,a0⟩
    | succ n ih =>
      refine ⟨?_,step _ ih.1 ih.2⟩
      rw [show s0+2*(n+1) = s0+2*n+1+1 by ring,flip,flip,ih.1]; rfl
  rcases le.lt_or_eq with lt|rfl
  · have : ∃ n, s = s0+2*n ∨ s = s0+2*n+1 := ⟨(s-s0)/2,by omega⟩
    obtain ⟨n,rfl|rfl⟩ := this
    · exact (run n).2.1
    · -- the vertex after a long edge is the next even vertex
      have b1 : (x (s0+2*n+1)).2 = true := by rw [flip,(run n).1]; rfl
      rw [←zero _ b1]; exact (run (n+1)).2.1
  · rw [(ahead_start m J (!m.faceDir) x t).1]

/-! ### The attracting end -/

omit simple in
theorem translate_add (r s : ℝ) (p : Space) : translate r (translate s p) = translate (r+s) p := by
  simp only [translate,cosh_add,sinh_add]; ext <;> simp <;> ring

omit simple in
/-- If a linear function is nonnegative along a translation orbit then it is nonnegative
at the attracting end. -/
theorem limit_nonneg {L α β γ : ℝ} (hL : 0 < L) (H : ∀ n : ℕ, 0 ≤ exp (n*L)*α+exp (-(n*L))*β+γ) : 0 ≤ α := by
  by_contra! neg
  obtain ⟨n,hn⟩ := exists_nat_gt ((|β|+|γ|)/(L*-α))
  have d : 0 < L*-α := mul_pos hL (neg_pos.mpr neg)
  rw [div_lt_iff₀ d] at hn
  have a : (n*L)*-α ≤ exp (n*L)*-α := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (n*L)]) (neg_pos.mpr neg).le
  have b : exp (-(n*L))*β ≤ |β| := by
    have e1 : exp (-(n*L)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc _ ≤ exp (-(n*L))*|β| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le
      _ ≤ 1*|β| := mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
      _ = _ := one_mul _
  have := H n
  have := le_abs_self γ
  nlinarith

omit simple in
theorem length_pos {g : D.Γ} (h : g ≠ 1) : 0 < D.length g := by
  rw [D.period]
  refine mul_pos ?_ (C.positiveLength _)
  rw [Nat.cast_pos,Int.natAbs_pos]
  intro z
  obtain ⟨b,e⟩ := D.power g
  rw [z,zpow_zero,mul_one,mul_inv_cancel] at e
  exact h e

omit simple in
/-- The attracting end lies strictly on the side on which all vertices lie. -/
theorem inner_of (side : Bool) (x : ℕ → Arc) (n : ℕ) (next : ∀ t, x (t+1) = m.after side (x t)) (closed : x n = x 0)
    (one : along m a x n ≠ 1)
    (weak : ∀ t s, t ≤ s → 0 ≤ sideOf m J side x t ((vertexFrame m J x s).L Lifted.base)) : Inner m J side x n := by
  have hx (t : ℕ) : x (t+n) = x t := by
    induction t with
    | zero => rw [zero_add,closed]
    | succ t ih => rw [show t+1+n = t+n+1 by ring,next,ih,next]
  have ha (t : ℕ) : along m a x (t+n) = along m a x n*along m a x t := by
    induction t with
    | zero => rw [zero_add]; exact (mul_one (M:=D.Γ) _).symm
    | succ t ih =>
      rw [show t+1+n = t+n+1 by ring]
      change along m a x (t+n)*arcStep m a (x (t+n)) = along m a x n*(along m a x t*arcStep m a (x t))
      rw [ih,hx]; exact mul_assoc (G:=D.Γ) _ _ _
  set g := along m a x n with hg
  have hW (t : ℕ) (p : Space) : (vertexFrame m J x (t+n)).L p = (J.T g).L ((vertexFrame m J x t).L p) := by
    change (J.T (along m a x (t+n))).L ((J.F (m.pathAt (x (t+n)) 0)).L p) = (J.T g).L ((J.T (along m a x t)).L ((J.F (m.pathAt (x t) 0)).L p))
    rw [ha,hx]; exact J.mul _ _ _
  intro e e1 e2 e3 t _
  set L := D.length g with hLdef
  have hL : 0 < L := length_pos one
  obtain ⟨M,hM⟩ := standard_exists J g false
  have hM' (p : Space) : M.L ((J.T g).L p) = translate L (M.L p) := by rw [hM]; simp [Motion.mirrorSign,hLdef]
  obtain ⟨_,q2⟩ := M.future e1 e2
  have q3 : translate L (M.L e) = exp L • M.L e := by rw [←hM',e3,map_smul]
  have shape : M.L e = (M.L e).1 • infinity := by
    have c1 := congrArg (fun p : Space => p.1) q3
    have c2 := congrArg (fun p : Space => p.2.1) q3
    simp only [translate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at c1 c2
    rw [←cosh_add_sinh] at c1
    have s0 : sinh L ≠ 0 := (sinh_pos_iff.mpr hL).ne'
    have z1 : (M.L e).2.1 = 0 := by
      have : (exp L-1)*(M.L e).2.1 = 0 := by linear_combination -c2
      exact (mul_eq_zero.mp this).resolve_left (by have := add_one_lt_exp hL.ne'; intro h; linarith)
    have z2 : (M.L e).2.2 = (M.L e).1 := mul_left_cancel₀ s0 (by linear_combination c1)
    ext <;> simp [infinity,z1,z2]
  -- the end is on the closed side of every edge
  have soft (t : ℕ) : 0 ≤ sideOf m J side x t e := by
    let p := M.L ((vertexFrame m J x t).L Lifted.base)
    have up : upper p := (M.time _).mpr (((vertexFrame m J x t).time _).mpr baseOk)
    have orbit (k : ℕ) : M.L ((vertexFrame m J x (t+k*n)).L Lifted.base) = translate (k*L) p := by
      induction k with
      | zero => simp [translate,p]
      | succ k ih => rw [show t+(k+1)*n = t+k*n+n by ring,hW,hM',ih,translate_add]; congr 1; push_cast; ring
    have pos : 0 < p.1+p.2.2 := by
      have u := up.1; have v := up.2
      simp only [lor,Lifted.dot] at u
      by_contra! c
      have := mul_nonneg (show 0 ≤ -(p.1+p.2.2) by linarith) (show 0 ≤ p.1-p.2.2 by linarith)
      nlinarith [sq_nonneg p.2.1]
    have H (k : ℕ) := weak t (t+k*n) (by omega)
    have back (k : ℕ) : (vertexFrame m J x (t+k*n)).L Lifted.base =
        exp (k*L) • (((p.1+p.2.2)/2) • M.L.symm infinity)+
          (1:ℝ) • (exp (-(k*L)) • (((p.1-p.2.2)/2) • M.L.symm (1,0,-1))+(1:ℝ) • (p.2.1 • M.L.symm (0,1,0))) := by
      apply M.L.injective
      rw [orbit]
      simp only [map_add,map_smul,M.L.apply_symm_apply]
      rw [←cosh_add_sinh,←cosh_sub_sinh]
      ext <;> simp only [translate,infinity,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    have A := limit_nonneg (α:=sideOf m J side x t (((p.1+p.2.2)/2) • M.L.symm infinity))
      (β:=sideOf m J side x t (((p.1-p.2.2)/2) • M.L.symm (1,0,-1))) (γ:=sideOf m J side x t (p.2.1 • M.L.symm (0,1,0))) hL fun k => by
      have := H k
      rw [back,sideOf_add,sideOf_add,one_mul,one_mul] at this
      linarith
    have ee : e = ((M.L e).1*(2/(p.1+p.2.2))) • (((p.1+p.2.2)/2) • M.L.symm infinity)+(0:ℝ) • (0:Space) := by
      apply M.L.injective
      rw [map_add,map_smul,map_smul,map_smul,M.L.apply_symm_apply,zero_smul,add_zero,smul_smul]
      conv_lhs => rw [shape]
      congr 1; field_simp
    rw [ee,sideOf_add,zero_mul,add_zero]
    exact mul_nonneg (mul_nonneg q2.le (div_nonneg zero_le_two pos.le)) A
  -- it is not on the line of the edge
  refine lt_of_le_of_ne (soft t) fun z => ?_
  have ms : Motion.mirrorSign side ≠ 0 := by cases side <;> simp [Motion.mirrorSign]
  obtain ⟨f,rfl⟩ := (vertexFrame m J x t).L.surjective e
  have z' := (mul_eq_zero.mp z.symm).resolve_left ms
  rw [Motion.volume] at z'
  rw [Motion.inner] at e1
  have f0 : 0 < f.1 := by
    have := ((vertexFrame m J x t).inv.future (e:=(vertexFrame m J x t).L f) (by rw [Motion.inner]; exact e1) e2).2
    change 0 < ((vertexFrame m J x t).L.symm ((vertexFrame m J x t).L f)).1 at this
    rwa [ContinuousLinearEquiv.symm_apply_apply] at this
  set u := outward m (x t) with hu
  have hu' : u.1*u.1+u.2*u.2 = 1 := outward_unit m (x t)
  have k : u.1*f.2.2-u.2*f.2.1 = 0 := by simpa [det3,Lifted.det,Lifted.base] using z'
  set c := u.1*f.2.1+u.2*f.2.2 with hc
  have a1 : f.2.1 = c*u.1 := by rw [hc]; linear_combination -f.2.1*hu'-u.2*k
  have a2 : f.2.2 = c*u.2 := by rw [hc]; linear_combination -f.2.2*hu'+u.1*k
  have sq : f.1^2 = c^2 := by
    simp only [lor,Lifted.dot,a1,a2] at e1; linear_combination e1+c^2*hu'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with r|r
  · -- the end is ahead: the next edge has turned away from it
    have ef : f = f.1 • Lifted.base+f.1 • ((0,u) : Space) := by
      ext <;> simp [Lifted.base]
      · rw [a1,r]
      · rw [a2,r]
    obtain ⟨n1,n2⟩ := edge m J side x next t
    have im : (vertexFrame m J x t).L f = (f.1*exp (-m.width (x t))) • (vertexFrame m J x (t+1)).L Lifted.base+
        (f.1*exp (-m.width (x t))) • (vertexFrame m J x (t+1)).L (0,inward m (x t)) := by
      conv_lhs => rw [ef]
      rw [map_add,map_smul,map_smul,n1,n2]
      simp only [velocity,Darts.Project.flow,Darts.Project.span,smul_add,smul_smul]
      have E : f.1*exp (-m.width (x t))*cosh (m.width (x t))+f.1*exp (-m.width (x t))*sinh (m.width (x t)) = f.1 := by
        rw [←mul_add,cosh_add_sinh,mul_assoc,←exp_add]; simp
      have rearr (r s : ℝ) (p q : Space) (h : r+s = f.1) : f.1 • p+f.1 • q = r • p+s • q+(r • q+s • p) := by
        rw [←h]; module
      exact rearr _ _ _ _ E
    have s1 := soft (t+1)
    rw [im,sideOf_add,(ahead_start m J side x (t+1)).1] at s1
    have s2 : sideOf m J side x (t+1) ((vertexFrame m J x (t+1)).L (0,inward m (x t))) =
        -(Motion.mirrorSign side*Lifted.det (inward m (x t)) (outward m (m.after side (x t)))) := by
      rw [sideOf,Motion.volume,next]; simp [det3,Lifted.det,Lifted.base]; ring
    rw [s2] at s1
    have := mul_pos (mul_pos f0 (exp_pos (-m.width (x t)))) (turn_pos m side (x t))
    linarith
  · -- the end is behind: the previous edge has turned away from it
    have ef : f = f.1 • Lifted.base+(-f.1) • ((0,u) : Space) := by
      ext <;> simp [Lifted.base]
      · rw [a1,r]; ring
      · rw [a2,r]; ring
    have n0 : n ≠ 0 := by rintro rfl; exact one rfl
    obtain ⟨t',ht'⟩ : ∃ t', t'+1 = t+n := ⟨t+n-1,by omega⟩
    have s1 := soft t'
    have im : exp L • (vertexFrame m J x t).L f = f.1 • (vertexFrame m J x (t'+1)).L Lifted.base+(-f.1) • (vertexFrame m J x (t'+1)).L (0,u) := by
      rw [←e3,ht',hW,hW,←map_smul,←map_smul,←map_smul,←map_smul,←map_add,←map_add]
      congr 2
    have s2 : 0 ≤ sideOf m J side x t' (exp L • (vertexFrame m J x t).L f+(0:ℝ) • (0:Space)) := by
      rw [sideOf_add,zero_mul,add_zero]; exact mul_nonneg (exp_pos _).le s1
    rw [zero_smul,add_zero,im,sideOf_add,side_end m J side x next,side_end m J side x next] at s2
    have tu := turn_pos m side (x t')
    rw [←next,ht',hx] at tu
    have s3 : Motion.mirrorSign side*det3 Lifted.base (0,inward m (x t')) Lifted.base = 0 := by simp [det3,Lifted.det,Lifted.base]
    have s4 : Motion.mirrorSign side*det3 Lifted.base (0,inward m (x t')) (0,u) = Motion.mirrorSign side*Lifted.det (inward m (x t')) u := by
      simp [det3,Lifted.det,Lifted.base]
    rw [s3,s4] at s2
    have := mul_pos f0 tu
    linarith

/-! ### The two kinds of circuits -/

omit simple in
theorem collapsed_step (h : m.collapse = true) (t : Fin 3) : arcStep m a (t,true) = 1 := by
  have : arcStep m a (t,true) = partStep m a (t,true) (m.width (t,true)) := rfl
  rw [this,(width_collapsed m h t).2,partStep,start_time]; exact inv_mul_cancel (G:=D.Γ) _

/-- The geodesic of an essential triangle lies on the inner side. -/
theorem inner_short (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after m.faceDir (x t)) (closed : x 3 = x 0)
    (one : along m a x 3 ≠ 1) : Inner m J m.faceDir x 3 := by
  refine inner_of m J _ x 3 next closed one ?_
  cases h : m.collapse with
  | false => exact generic_side m J simple h _ x next
  | true =>
    cases b : (x 0).2 with
    | false => exact collapsed_short m J simple h x next b
    | true =>
      exfalso; apply one
      have bit (n : ℕ) : x n = ((x n).1,true) := by
        induction n with
        | zero => exact Prod.ext rfl b
        | succ n ih =>
          refine Prod.ext rfl ?_
          rw [next,ih,collapsed_after m h]; simp
      have st (n : ℕ) : arcStep m a (x n) = 1 := by rw [bit n]; exact collapsed_step m h _
      change ((1*arcStep m a (x 0))*arcStep m a (x 1))*arcStep m a (x 2) = (1:D.Γ)
      rw [st,st,st]; simp

/-- The geodesic of an essential hexagon lies on the inner side. -/
theorem inner_long (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after (!m.faceDir) (x t)) (closed : x 6 = x 0) (first : (x 0).2 = false)
    (one : along m a x 6 ≠ 1) : Inner m J (!m.faceDir) x 6 := by
  refine inner_of m J _ x 6 next closed one ?_
  cases h : m.collapse with
  | false => exact generic_side m J simple h _ x next
  | true => exact collapsed_long m J simple h x next first

#print axioms inner_short
#print axioms inner_long
end
end Klein.Pants.Weave.Paving
