import NPatch

/-! # The glued model over a quotient: the charts
In the chart around every point of the glued surface, inside a hexagon, on a seam, or on a cuff
with an arbitrary twist, the map to the quotient is the projection. The charts are those of
the proof that the glued surface is locally hyperbolic. -/
namespace Klein.Hexagonal.Fit
open Set Metric UnitVector Klein.Hexagonal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {p : Marking} {T : Type} {proj : UnitVector → T} (F : Fit p proj)

/-- Reflection in a seam reverses the coordinate along the cuff that starts there. -/
theorem frame_reflect (v : Fin 4) (j : Fin 3) (q : UnitVector) :
    frame p v (j+1) (reflection (width p (edgeAt v 0)) (width p (edgeAt v 1)) (width p (edgeAt v 2)) (2*(j.val : Fin 6)+1) q) =
      flipX (frame p v (j+1) q) := by
  let G := frame p v (j+1)
  let m := reflection (width p (edgeAt v 0)) (width p (edgeAt v 1)) (width p (edgeAt v 2)) (2*(j.val : Fin 6)+1)
  have gx (q) : (G q).x = support (width p (edgeAt v 0)) (width p (edgeAt v 1)) (width p (edgeAt v 2)) (2*(j.val : Fin 6)+1) q := by
    have : 2*((j+1 : Fin 3).val : Fin 6)-1 = 2*(j.val : Fin 6)+1 := by revert j; decide
    rw [←this]
    exact cuff_frame_x (width_pos p _) (width_pos p _) (width_pos p _) (j+1) q
  have x : (G (m q)).x = (flipX (G q)).x := by
    change _ = -(G q).x
    rw [gx,gx]; exact reflection_support _ _ _ _ _
  have fl (r : UnitVector) (h : r.x = 0) : flipX r = r := equal_xy (by change -r.x = r.x; rw [h,neg_zero]) rfl
  have d (r : UnitVector) (h : r.x = 0) : pair (G (m q)) r = pair (flipX (G q)) r := by
    have fx : m (G.symm r) = G.symm r := reflection_fix _ _ _ _ _ (by rw [←gx,G.apply_symm_apply,h])
    rw [←cosh_dist,←cosh_dist]
    congr 1
    calc dist (G (m q)) r = dist (G (m q)) (G (m (G.symm r))) := by rw [fx,G.apply_symm_apply]
      _ = dist (G q) r := by rw [G.dist_eq,m.dist_eq,←G.dist_eq,G.apply_symm_apply]
      _ = dist (flipX (G q)) (flipX r) := (flipX.dist_eq _ _).symm
      _ = _ := by rw [fl r h]
  have t := d base rfl
  have n := d (north 1 base) (by simp [north,east,swap,base])
  simp only [pair,base,mul_one,mul_zero,sub_zero] at t
  simp only [pair,north,east,swap,base,mul_one,mul_zero,sub_zero,add_zero] at n
  rw [t] at n
  exact equal_xy x (mul_right_cancel₀ (Real.sinh_pos_iff.mpr one_pos).ne' (sub_right_injective n))

theorem star_value {i : Fin 6} (C : CuffStar p i) {x : Raw} (h : C.live (sheet x)) :
    F.fold ((net p).point x) = proj (((shiftEast (signed (C.sign true) (C.s true))).trans (F.pose (origin i).1 true (origin i).2)) (C.dev x)) := by
  obtain ⟨e,k,t,rfl,a⟩ := C.live_cases h
  rw [C.dev_raw,F.fold_point]
  refine (F.port_eq (terminal i e).1 k (terminal i e).2 t).trans ?_
  let q := frame p (terminal i e).1 (terminal i e).2 (develop (corners (width p) (terminal i e).1) t)
  obtain ⟨n,hn⟩ := period_shift a
  have sn : signed k (-C.s e) = -signed k (C.s e) := by cases k <;> rfl
  have zero (r : UnitVector) : shiftEast 0 r = r := by apply equal_xy <;> simp [shiftEast,east]
  change proj (F.pose _ true _ (orientX k q)) = proj (F.pose _ true _ (shiftEast _ (collarTurn e (orientX k (shiftEast (-C.s e) q)))))
  rw [orient_east,turn_east,east_add,sn]
  cases e
  · have g := F.glue_mod (i:=i) (s:=signed (C.sign true) (C.s true)+signed k (C.s false)) (t:=0) (by
      obtain ⟨_,_,m,hm⟩ := C.glued
      exact ⟨m+n,by rw [hn]; push_cast; linarith⟩) (orientX k q)
    rw [zero] at g
    refine g.trans ?_
    simp only [signed,Bool.false_eq_true,if_false,neg_neg]
  · have g := F.shift_mod (v:=(origin i).1) (b:=true) (j:=(origin i).2)
      (s:=signed (C.sign true) (C.s true)+signed true (-signed k (C.s true))) (t:=0) ⟨-n,by
        rw [(ports i).1,hn]; simp only [signed]; push_cast; simp⟩ (orientX k q)
    rw [zero] at g
    exact g.symm

theorem interior (v : Fin 4) (b : Bool) (x : Hull) (hx : ¬ OnSide x) :
    Follows proj F.fold (place p v b x) := by
  let V := corners (width p) v
  have sep : ∃ R : ℝ, 0 < R ∧ ∀ y : Hull, OnSide y → R ≤ chordCost V x y :=
    clearance_off (width_pos p _) (width_pos p _) (width_pos p _) x hx
  have fill : ∃ B : ℝ, 0 < B ∧ Metric.ball (develop V x) B ⊆ range (develop V) := by
    obtain ⟨B,hB,k⟩ := tile_sector (width_pos p (edgeAt v 0)) (width_pos p (edgeAt v 1))
      (width_pos p (edgeAt v 2)) x
    exact ⟨B,hB,fun q hq => (k q hq).mpr fun i hi => (hx ⟨i,hi⟩).elim⟩
  obtain ⟨R,hR,h⟩ := sep
  obtain ⟨B,hB,k⟩ := fill
  let r := min (R/3) B
  have hr : 0 < r := lt_min (by positivity) hB
  have jump (y z : Raw) (s : sheet y = (v,b))
      (d : dist (view p y) (view p (v,b,x)) < 3*r)
      (l : (net p).leg y z 0 ∨ (net p).leg z y 0) :
      sheet z = (v,b) ∧ view p y = view p z := by
    have off : ¬ OnSide y.2.2 := by
      intro on
      obtain ⟨w,c,t⟩ := y
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
      have ge := h t on
      rw [chord_dist,dist_comm] at ge
      exact (not_lt_of_ge ge) (lt_of_lt_of_le d (by linarith only [show r ≤ R/3 from min_le_left _ _]))
    rcases cross_of_leg l with ⟨e,f⟩ | ⟨j,t,g,_⟩ | ⟨i,e,b',c',u,t,_,eq,_⟩
    · exact ⟨e.symm.trans s,f⟩
    · exact (off (g.symm ▸ seamPoint_onSide j t)).elim
    · rw [eq] at off
      exact (off (rim_onSide _ _ _)).elim
  let P : Patch p := ⟨fun i => i = (v,b),view p,(v,b,x),rfl,r,hr,
    fun _ _ _ _ _ => (chord_dist _ _ _).ge,jump⟩
  refine P.follow (((frame p v 0).trans (orientX b)).trans (F.pose v b 0)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨y,hy⟩ := k (Metric.ball_subset_ball (show r ≤ B from min_le_right _ _) hq)
    exact ⟨(v,b,y),rfl,hy⟩
  · intro y z hy hz
    have sy : sheet y = (v,b) := hy.1
    have sz : sheet z = (v,b) := hz.1
    exact (net p).le (.one (direct p (sy.trans sz.symm)))
  · rintro ⟨w,d,y⟩ hy
    change (w,d) = (v,b) at hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
    exact F.fold_point _

theorem seam (v : Fin 4) (b : Bool) (x : Hull) (j : Fin 3)
    (hx : LiesOn (2*(j.val : Fin 6)+1) x)
    (off : ∀ k, k ≠ (2*(j.val : Fin 6)+1) → ¬ LiesOn k x) :
    Follows proj F.fold (place p v b x) := by
  let i := 2*(j.val : Fin 6)+1
  let a := width p (edgeAt v 0)
  let d := width p (edgeAt v 1)
  let c := width p (edgeAt v 2)
  have ha : 0 < a := width_pos p _
  have hd : 0 < d := width_pos p _
  have hc : 0 < c := width_pos p _
  let f := develop (tile a d c)
  let o := f x
  let m := reflection a d c i
  let S := support a d c i
  have fix (q : UnitVector) (h : S q = 0) : m q = q := reflection_fix a d c i q h
  have fixo : m o = o := fix o ((support_develop_zero ha hd hc i x).mpr hx)
  have radius (q : UnitVector) : dist (m q) o = dist q o := by
    exact (congrArg (dist (m q)) fixo.symm).trans (m.dist_eq q o)
  let g (t : Bool) (y : Hull) := if t then f y else m (f y)
  let dev (y : Raw) := g y.2.1 y.2.2
  have center : dev (v,b,x) = o := by
    cases b
    · exact fixo
    · rfl
  have gd (t : Bool) (y z : Hull) : dist (g t y) (g t z) =
      chordCost (corners (width p) v) y z := by
    rw [chord_dist]
    cases t
    · exact m.dist_eq _ _
    · rfl
  have gr (t : Bool) (y : Hull) : dist (g t y) o = dist (f y) o := by
    cases t
    · exact radius _
    · rfl
  obtain ⟨R,hR,k⟩ := local_supports ha hd hc x
  let r := R / 3
  have hr : 0 < r := by unfold r; positivity
  have hrR : 3*r = R := by unfold r; ring
  have inside (q : UnitVector) (h : dist q o < r) (u : 0 ≤ S q) :
      ∃ y, f y = q := by
    apply (tile_halfplanes ha hd hc q).mpr
    intro l
    by_cases e : l = i
    · exact e.symm ▸ u
    exact (k q (lt_of_lt_of_le h (by linarith only [hr,hrR])) l (off l e)).le
  have nearSide {t : Bool} {y : Hull} {l : Fin 6}
      (h : dist (g t y) o < 3*r) (hy : LiesOn l y) : l = i := by
    by_contra ne
    rw [gr,hrR] at h
    exact (k (f y) h l (off l ne)).ne' ((support_develop_zero ha hd hc l y).mpr hy)
  have jump (y z : Raw) (s : y.1 = v)
      (h : dist (dev y) (dev (v,b,x)) < 3*r)
      (l : (net p).leg y z 0 ∨ (net p).leg z y 0) : z.1 = v ∧ dev y = dev z := by
    rw [center] at h
    rcases cross_of_leg l with ⟨e,t⟩|⟨u,w,su,sz,sy⟩|⟨u,e,b',c',s',t',_,eq,_⟩
    · obtain ⟨w,yb,t₁⟩ := y
      obtain ⟨w',zb,t₂⟩ := z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      change w = v at s
      subst w
      have ft : f t₁ = f t₂ := t
      exact ⟨rfl,by simp only [dev,g,ft]⟩
    · have on : LiesOn (2 * (u.val : Fin 6) + 1) y.2.2 := su.symm ▸ seamPoint_liesOn u w
      have side : LiesOn i y.2.2 := nearSide h on ▸ on
      have e : m (f y.2.2) = f y.2.2 :=
        fix _ ((support_develop_zero ha hd hc i _).mpr side)
      refine ⟨sz.symm.trans s,?_⟩
      simp only [dev,g,←sy,e,ite_self]
    · rw [eq] at h
      have e := nearSide h (rim_liesOn (terminal u e).2 (width p u) s')
      have ne : ∀ k l : Fin 3, 2 * (k.val : Fin 6) ≠ 2 * (l.val : Fin 6) + 1 := by decide
      exact (ne _ j e).elim
  let P : Patch p := ⟨fun s => s.1 = v,dev,(v,b,x),rfl,r,hr,by
    intro w t y z e
    change w = v at e
    subst w
    exact (gd t y z).le,jump⟩
  have mixed (y z : Hull) (hy : dist (f y) o < r) (hz : dist (m (f z)) o < r) :
      (net p).gap (v,true,y) (v,false,z) ≤ dist (f y) (m (f z)) := by
    have h₁ : 0 ≤ S (f y) := support_develop_nonneg ha hd hc i _
    have h₂ : S (m (f z)) ≤ 0 :=
      (reflection_support a d c i _).le.trans
        (neg_nonpos.mpr (support_develop_nonneg ha hd hc i _))
    obtain ⟨q,hq,between⟩ := split_mix (f y) (m (f z)) S (linear_support a d c i) h₁ h₂
    obtain ⟨w,hw⟩ := inside q (between.ball o hy hz) hq.ge
    have side : LiesOn i w := (support_develop_zero ha hd hc i _).mp
      ((congrArg S hw).trans hq)
    obtain ⟨s,_,es⟩ := side.seam (j:=j)
    have eq : place p v true w = place p v false w := by rw [←es]; exact seams p v true j s
    have fw : m (f w) = q := by rw [hw]; exact fix q hq
    have a₁ : dist (place p v true y) (place p v true w) ≤ dist (f y) q := by
      rw [←hw]
      exact (net p).realized (direct p (x:=(v,true,y)) (y:=(v,true,w)) rfl)
    have a₂ : dist (place p v false w) (place p v false z) ≤ dist q (m (f z)) := by
      rw [←fw,m.dist_eq]
      exact (net p).realized (direct p (x:=(v,false,w)) (y:=(v,false,z)) rfl)
    rw [eq] at a₁
    rw [←between.split]
    exact (dist_triangle _ _ _).trans (add_le_add a₁ a₂)
  refine P.follow ((frame p v (j+1)).trans (F.pose v true (j+1))) ?_ ?_ ?_
  · intro q hq
    change dist q (dev (v,b,x)) < r at hq
    rw [center] at hq
    rcases le_total 0 (S q) with h|h
    · obtain ⟨y,hy⟩ := inside q hq h
      exact ⟨(v,true,y),rfl,hy⟩
    · have h' : 0 ≤ S (m q) :=
        (neg_nonneg.mpr h).trans (reflection_support a d c i q).ge
      obtain ⟨y,hy⟩ := inside (m q) ((radius q).trans_lt hq) h'
      exact ⟨(v,false,y),rfl,(congrArg m hy).trans (reflection_twice _ _ _ _ _)⟩
  · rintro ⟨w,t,y⟩ ⟨u,s,z⟩ ⟨hw,hy⟩ ⟨hu,hz⟩
    change w = v at hw
    change u = v at hu
    subst w u
    change dist (g t y) (dev (v,b,x)) < r at hy
    change dist (g s z) (dev (v,b,x)) < r at hz
    rw [center] at hy hz
    change _ ≤ dist (g t y) (g s z)
    by_cases eq : t = s
    · subst s
      rw [gd]
      exact (net p).le (.one (.inside ..))
    cases t <;> cases s
    · exact (eq rfl).elim
    · rw [Net.comm,dist_comm]
      exact mixed z y hz hy
    · exact mixed y z hy hz
    · exact (eq rfl).elim
  · rintro ⟨w,t,y⟩ hy
    change w = v at hy
    subst hy
    rw [F.fold_point,F.port_eq w t (j+1)]
    cases t
    · change proj (F.pose w true (j+1) (flipX (frame p w (j+1) (f y)))) = proj (F.pose w true (j+1) (frame p w (j+1) (m (f y))))
      rw [frame_reflect]
    · rfl

theorem star {i : Fin 6} (C : CuffStar p i) :
    Follows proj F.fold ((net p).point C.anchor) := by
  obtain ⟨A,hA,a⟩ := C.safe_radius
  obtain ⟨B,hB,b⟩ := C.fill_radius
  obtain ⟨D,hD,d⟩ := C.upper_radius
  let r := min (A/3) (min B D)
  have hr : 0 < r := lt_min (by positivity) (lt_min hB hD)
  have ra : 3*r ≤ A := by linarith only [show r ≤ A/3 from min_le_left _ _]
  have rb : r ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have rd : r ≤ D := (min_le_right _ _).trans (min_le_right _ _)
  refine (C.patch a hr ra).follow ((shiftEast (signed (C.sign true) (C.s true))).trans (F.pose (origin i).1 true (origin i).2)) ?_ ?_ (fun x hx => F.star_value C hx)
  · change ∀ q ∈ Metric.ball (C.dev C.anchor) r, ∃ x, C.live (sheet x) ∧ C.dev x = q
    rw [C.anchor_dev]
    exact fun q h => b q (Metric.ball_subset_ball rb h)
  · intro x y hx hy
    have t {z : Raw} (h : (C.patch a hr ra).near z) : dist (C.dev z) base < D := by
      have k : dist (C.dev z) (C.dev C.anchor) < r := h.2
      rw [C.anchor_dev] at k
      exact k.trans_le rd
    exact d x y hx.1 hy.1 (t hx) (t hy)

theorem cuffs (i : Fin 6) (b : Bool) (s : ℝ) (hs : s ∈ Icc 0 (width p i)) : Follows proj F.fold (cuffBank p i true b s) := by
  obtain ⟨k,t,m⟩ := other_bank (u:=shift p i) (width_pos p i) b hs
  let C : CuffStar p i := ⟨fun e => if e then s else t,fun e => if e then b else k,m⟩
  exact F.star C

theorem off (z : Glued p)
    (h : z ∉ ⋃ i, range (cuffCircle p i true)) : Follows proj F.fold z := by
  revert h
  refine Quotient.inductionOn z ?_
  rintro ⟨v,b,x⟩ h
  rcases tile_cases x with a|⟨j,hj,off⟩|⟨j,hj⟩
  · exact F.interior v b x a
  · exact F.seam v b x j hj off
  obtain ⟨i,hi,_⟩ := uses (v,j)
  have et : ∃ e, (v,j) = terminal i e := hi.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)
  obtain ⟨e,u⟩ := et
  obtain ⟨s,hs,rfl⟩ := hj.rim (width_pos p i)
  have a : (net p).point (v,b,rim j (width p i) s) = cuffBank p i e b s :=
    congrArg (fun P => (net p).point (bank P b (width p i) s)) u
  apply False.elim
  apply h
  refine mem_iUnion.mpr ⟨i,?_⟩
  change (net p).point (v,b,rim j (width p i) s) ∈ range (cuffCircle p i true)
  rw [a]
  have w : cuffBank p i e b s ∈ range (cuffCircle p i e) :=
    ⟨_,cuffCircle_signed p i e b hs⟩
  cases e
  · rwa [cuffCircle_same_image]
  · exact w

/-- In the chart around every point the map is the projection. -/
theorem follows (z : Glued p) : Follows proj F.fold z := by
  by_cases k : z ∈ ⋃ i, range (cuffCircle p i true)
  · obtain ⟨i,b,s,hs,rfl⟩ := on_cuff k
    exact F.cuffs i b s hs
  exact F.off z k

#print axioms follows
end
end Klein.Hexagonal.Fit
