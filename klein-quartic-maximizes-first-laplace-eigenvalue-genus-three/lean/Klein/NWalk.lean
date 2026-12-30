import NTile

/-! # Short arcs between two cuffs
A geodesic starts on cuff 0 of a tile and stops on some lift of cuff 1.
If it is shorter than 4.19, that lift is the one seen from cuff 0 after
crossing only seams that end on cuff 0. This is the uniqueness of the
simple arc in a pair of pants, obtained here from lengths alone. -/
namespace Klein.Hex
open Real Filter Topology
noncomputable section

/-- Tiles reached from T without leaving cuff 0. -/
inductive Near (T : Tile) : Tile → Prop where
  | base : Near T T
  | turn {U} (h : Near T U) (i : Fin 3) (hi : i ≠ 2) : Near T (U.turn i)

/-- What the surface supplies about a family of tiles. -/
structure World (x w : Sp) (e : ℝ) (G : Tile → Prop) : Prop where
  ok : ∀ T, G T → T.Ok
  turn : ∀ T, G T → ∀ i, G (T.turn i)
  free : ∀ T, G T → ∀ u, 0 < u → u < e → ∀ c, lo (T.cuff c) (go x w u) ≠ 0
  out : ∀ T, G T → ¬ T.In (go x w e)
  ends : ∀ T, G T → ∀ c, c ≠ 1 → lo (T.cuff c) (go x w e) ≠ 0

variable {x w : Sp} {e : ℝ} {G : Tile → Prop} {T : Tile}

theorem Near.good (W : World x w e G) (h : G T) {U : Tile} (n : Near T U) : G U := by
  induction n with
  | base => exact h
  | turn _ i _ ih => exact W.turn _ ih i

theorem Near.first (W : World x w e G) (h : G T) {U : Tile} (n : Near T U) :
    U.cuff 0 = T.cuff 0 := by
  induction n with
  | base => rfl
  | @turn V b i hi ih =>
    rw [←ih]
    exact flip_fix ((W.ok V (b.good W h)).square 0 i (by
      fin_cases i <;> first | (exact absurd rfl hi) | decide))

/-- One exit: the walk ends on cuff 1 or crosses a seam. -/
theorem World.step (W : World x w e G) (tr : Track x w) (h : G T) {τ : ℝ} (p : 0 ≤ τ)
    (lt : τ < e) (start : T.Enter x w τ) :
    lo (T.cuff 1) (go x w e) = 0 ∨
    ∃ t, τ < t ∧ t < e ∧ ∃ i, lo (T.seam i) (go x w t) = 0 ∧
      lo (T.seam i) (go x w τ) ≠ 0 ∧ (T.turn i).Enter x w t := by
  obtain ⟨t,a,b,c⟩ := leave (W.ok T h) tr lt start (W.out T h)
  rcases c with ⟨c,z⟩|⟨te,i,z,pos,en⟩
  · have te : t = e := by
      by_contra ne
      exact W.free T h t (p.trans_lt a) (b.lt_of_ne ne) c z
    subst t
    left
    by_cases c1 : c = 1
    · rwa [c1] at z
    · exact (W.ends T h c c1 z).elim
  · exact Or.inr ⟨t,a,te,i,z,(pos τ a).ne',en⟩

/-- Costs multiply along the walk. -/
theorem cosh_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cosh a*cosh b ≤ cosh (a+b) := by
  rw [cosh_add]
  exact le_add_of_nonneg_right (mul_nonneg (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr hb))

theorem cost (tr : Track x w) {n m : Sp} (nn : lo n n = -1) (mm : lo m m = -1)
    {s t : ℝ} (a : lo n (go x w s) = 0) (b : lo m (go x w t) = 0) {k : ℝ} (h : k ≤ lo n m) :
    k ≤ cosh (t-s) := h.trans ((le_abs_self _).trans (tr.gap nn mm a b))

/-- After the opposite seam there is no time for a wrong cuff. -/
theorem World.far (W : World x w e G) (tr : Track x w) (h : G T)
    (short : cosh e < 34) (on : lo (T.cuff 0) (go x w 0) = 0) {t : ℝ} (p : 0 < t) (te : t < e)
    (z : lo (T.seam 2) (go x w t) = 0) (en : (T.turn 2).Enter x w t) :
    lo (T.cuff 1) (go x w e) = 0 := by
  have o := W.ok T h
  have o₁ := o.turn 2
  have g₁ := W.turn T h 2
  have fix : (T.turn 2).cuff 1 = T.cuff 1 := flip_fix (o.square 1 2 (by decide))
  rcases W.step tr g₁ p.le te en with d|⟨s,ts,se,i,zs,nz,en₂⟩
  · rwa [fix] at d
  have hi : i ≠ 2 := by
    rintro rfl
    apply nz
    change lo (flip (T.seam 2) (T.seam 2)) _ = 0
    rw [flip_self (o.seam 2),z,neg_zero]
  have away : 19.5 ≤ cosh s := by
    have e₀ : lo (T.cuff 0) ((T.turn 2).seam i) =
        lo (T.cuff 0) (T.seam i) + 2*lo (T.seam i) (T.seam 2)*lo (T.cuff 0) (T.seam 2) := by
      change lo (T.cuff 0) (flip (T.seam 2) (T.seam i)) = _
      rw [lo_comm,lo_flip,lo_comm (T.seam 2) (T.cuff 0),lo_comm (T.seam i) (T.cuff 0)]
    have low : 19.5 ≤ lo (T.cuff 0) ((T.turn 2).seam i) := by
      rw [e₀,o.square 0 i (by fin_cases i <;> first | (exact absurd rfl hi) | decide)]
      have a := o.wide i 2 hi
      have b := o.high 0 2 rfl
      nlinarith only [a,b]
    simpa using cost tr (o.cuff 0) (o₁.seam i) on zs low
  have total (r : ℝ) (sr : s ≤ r) (re : r ≤ e) (k : ℝ) (kr : k ≤ cosh (r-s)) : 19.5*k < 34 := by
    have a := cosh_split (p.trans ts).le (sub_nonneg.mpr sr)
    rw [add_sub_cancel] at a
    have b : cosh r ≤ cosh e := by
      rw [cosh_le_cosh,abs_of_pos ((p.trans ts).trans_le sr),
        abs_of_pos (((p.trans ts).trans_le sr).trans_le re)]
      exact re
    have q := one_le_cosh (r-s)
    nlinarith only [a,b,short,kr,q,away]
  have g₂ := W.turn _ g₁ i
  have back : lo (((T.turn 2).turn i).seam i) (go x w s) = 0 := by
    change lo (flip ((T.turn 2).seam i) ((T.turn 2).seam i)) _ = 0
    rw [flip_self (o₁.seam i),zs,neg_zero]
  rcases W.step tr g₂ (p.trans ts).le se en₂ with d|⟨r,sr,re,j,zr,nr,_⟩
  · by_cases i0 : i = 0
    · subst i
      have f : ((T.turn 2).turn 0).cuff 1 = (T.turn 2).cuff 1 :=
        flip_fix (o₁.square 1 0 (by decide))
      rwa [f,fix] at d
    · have i1 : i = 1 := by
        omega
      subst i
      have o₂ := o₁.turn 1
      have q := cost tr (k := 2.7) (o₂.seam 1) (o₂.cuff 1) back d
        (by rw [lo_comm]; exact o₂.high 1 1 rfl)
      have := total e se.le le_rfl _ q
      norm_num at this
  · have o₂ := o₁.turn i
    have ij : i ≠ j := by rintro rfl; exact nr back
    have q := cost tr (o₂.seam i) (o₂.seam j) back zr (o₂.wide i j ij)
    have := total r sr.le re.le _ q
    norm_num at this

/-- Induction on the number of seams at cuff 0 that can still be paid for. -/
theorem World.stay (W : World x w e G) (tr : Track x w) (h : G T) (short : cosh e < 34)
    (on : lo (T.cuff 0) (go x w 0) = 0) (n : ℕ) :
    ∀ U, Near T U → ∀ τ, 0 ≤ τ → τ < e → U.Enter x w τ →
      (∃ i, lo (U.seam i) (go x w τ) = 0) → cosh (e-τ) < 3.62^n →
      ∃ V, Near T V ∧ lo (V.cuff 1) (go x w e) = 0 := by
  induction n with
  | zero =>
    intro U _ τ _ _ _ _ c
    have := one_le_cosh (e-τ)
    rw [pow_zero] at c
    linarith only [this,c]
  | succ n ih =>
    intro U hU τ p lt en ⟨i,zi⟩ c
    have gU := hU.good W h
    have o := W.ok U gU
    rcases W.step tr gU p lt en with d|⟨t,a,te,j,z,nz,en₂⟩
    · exact ⟨U,hU,d⟩
    have ij : i ≠ j := by rintro rfl; exact nz zi
    by_cases j2 : j = 2
    · subst j
      exact ⟨U,hU,W.far tr gU short (by rw [hU.first W h]; exact on) (p.trans_lt a) te z en₂⟩
    · refine ih _ (hU.turn j j2) t (p.trans a.le) te en₂ ⟨j,?_⟩ ?_
      · change lo (flip (U.seam j) (U.seam j)) _ = 0
        rw [flip_self (o.seam j),z,neg_zero]
      · have q := cost tr (o.seam i) (o.seam j) zi z (o.wide i j ij)
        have s := cosh_split (sub_nonneg.mpr a.le) (sub_nonneg.mpr te.le)
        rw [show t-τ+(e-t) = e-τ by ring] at s
        rw [pow_succ] at c
        have u := cosh_pos (e-t)
        nlinarith only [q,s,c,u]

/-- The simple arc theorem, by length. -/
theorem World.arrive (W : World x w e G) (tr : Track x w) (h : G T) (pos : 0 < e)
    (short : cosh e < 34) (on : lo (T.cuff 0) (go x w 0) = 0) (en : T.Enter x w 0) :
    ∃ V, Near T V ∧ lo (V.cuff 1) (go x w e) = 0 := by
  have o := W.ok T h
  rcases W.step tr h le_rfl pos en with d|⟨t,a,te,j,z,_,en₂⟩
  · exact ⟨T,.base,d⟩
  by_cases j2 : j = 2
  · subst j
    exact ⟨T,.base,W.far tr h short on a te z en₂⟩
  · refine W.stay tr h short on 3 _ (.turn .base j j2) t a.le te en₂ ⟨j,?_⟩ ?_
    · change lo (flip (T.seam j) (T.seam j)) _ = 0
      rw [flip_self (o.seam j),z,neg_zero]
    · have : cosh (e-t) ≤ cosh e := by
        rw [cosh_le_cosh,abs_of_pos (sub_pos.mpr te),abs_of_pos pos]
        linarith only [a]
      norm_num
      linarith only [this,short]

#print axioms World.arrive
end
end Klein.Hex
