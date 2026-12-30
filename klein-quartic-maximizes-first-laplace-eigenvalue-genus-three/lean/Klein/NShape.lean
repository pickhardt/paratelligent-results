import NRoll

/-! # Constructing the hexagon
From a relation between three translations and disjointness of the
first two axes, both the seams and the inward normals are explicit. -/
namespace Klein.Hex
open Real
noncomputable section
set_option maxHeartbeats 1600000

theorem lo_neg (u v : Sp) : lo (-u) v = -lo u v := by simp [lo]; ring
theorem lo_neg' (u v : Sp) : lo u (-v) = -lo u v := by simp [lo]; ring

/-- A translation fixes only the normal of its axis. -/
theorem fixed {q v : Sp} (qq : lo q q = -1) (vv : lo v v = -1) {a : ℝ} (one : 1 < cosh a)
    (h : roll q a v = v) : v = q ∨ v = -q := by
  let z := v + lo v q • q
  have qz : lo q z = 0 := by
    simp only [z,lo_add',lo_smul',qq,lo_comm q v]; ring
  have z₁ : (cosh a-1) • z = (-sinh a) • cr q z := by
    have e : cr q z = cr q v := by ext <;> simp [z,cr] <;> ring
    rw [e]
    have : roll q a v - v = (cosh a-1) • z + sinh a • cr q v := by
      simp only [roll,z]; module
    rw [h,sub_self] at this
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left this.symm
  have z₂ : (cosh a-1) • cr q z = (-sinh a) • z := by
    have e : (cosh a-1) • cr q z = cr q ((cosh a-1) • z) := by ext <;> simp [cr] <;> ring
    have f : cr q ((-sinh a) • cr q z) = (-sinh a) • cr q (cr q z) := by
      ext <;> simp [cr] <;> ring
    rw [e,z₁,f,cr_cr,qz,qq]; module
  have z₃ : ((cosh a-1)^2-sinh a^2) • z = 0 := by
    have : (cosh a-1) • ((cosh a-1) • z) = (sinh a^2) • z := by
      rw [z₁,smul_comm,z₂]; module
    rw [sub_smul,←this]; module
  have ne : (cosh a-1)^2-sinh a^2 ≠ 0 := by
    rw [sinh_sq]; intro h; nlinarith only [h,one]
  have z0 : z = 0 := (smul_eq_zero.mp z₃).resolve_left ne
  have ev : v = (-lo v q) • q := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z0
  have sq : lo v q*lo v q = 1 := by
    have := vv
    rw [ev] at this
    simp only [lo_smul,lo_smul',qq] at this
    linear_combination -this
  rcases mul_self_eq_one_iff.mp sq with r|r <;> rw [r] at ev
  · right; rw [ev]; module
  · left; rw [ev]; module

/-- The shape of the hexagon next to the cuff with normal n. -/
structure Shape (n m q : Sp) (h k r a b : ℝ) where
  T : Tile
  o : Sp
  e : ℝ
  sign : e*e = 1
  cuff₀ : T.cuff 0 = e • n
  cuff₁ : ∃ s : ℝ, s*s = 1 ∧ T.cuff 1 = s • m
  cuff₂ : ∃ s : ℝ, s*s = 1 ∧ T.cuff 2 = s • q
  facing : 0 < lo (T.cuff 0) (T.cuff 1)
  point : lo o o = 1
  upper : 0 < o.1
  on₀ : lo (T.cuff 0) o = 0
  onSeam : lo (T.seam 0) o = 0
  next : T.seam 1 = far o (T.seam 0) h
  cuffUnit : ∀ i, lo (T.cuff i) (T.cuff i) = -1
  seamUnit : ∀ i, lo (T.seam i) (T.seam i) = -1
  square : ∀ i j, i.val+j.val ≠ 2 → lo (T.cuff i) (T.seam j) = 0
  opposite : ∀ i j, i.val+j.val = 2 → 0 < lo (T.cuff i) (T.seam j)
  side₀ : lo (T.seam 0) (T.seam 1) = cosh h
  side₁ : lo (T.seam 0) (T.seam 2) = cosh k
  side₂ : lo (T.seam 1) (T.seam 2) = cosh r
  ahead : ∀ x, lo x x = 1 → 0 < x.1 → lo (T.cuff 0) x = 0 →
    0 < lo (T.cuff 1) x ∧ 0 < lo (T.cuff 2) x ∧ 0 < lo (T.seam 2) x
  roll₀ : ∀ v, flip (T.seam 1) (flip (T.seam 0) v) = roll n (a*(2*h)) v
  roll₁ : ∀ v, flip (T.seam 2) (flip (T.seam 0) v) = roll m (-(b*(2*k))) v

theorem roll_sign {s : ℝ} (ss : s*s = 1) (n : Sp) (a : ℝ) (v : Sp) :
    roll (s • n) a v = roll n (s*a) v := by
  rcases mul_self_eq_one_iff.mp ss with r|r <;> subst r
  · simp
  · have := roll_neg n (-a) v
    rw [neg_neg] at this
    simpa using this

/-- Two upper points have positive inner product. -/
theorem upper_pos {x y : Sp} (xx : lo x x = 1) (yy : lo y y = 1) (hx : 0 < x.1) (hy : 0 < y.1) :
    0 < lo x y := by
  unfold lo at *
  have c : (x.2.1*y.2.1+x.2.2*y.2.2)^2 ≤ (x.2.1^2+x.2.2^2)*(y.2.1^2+y.2.2^2) := by
    nlinarith only [sq_nonneg (x.2.1*y.2.2-x.2.2*y.2.1)]
  have : (x.2.1*y.2.1+x.2.2*y.2.2)^2 < (x.1*y.1)^2 := by
    have e : (x.1*y.1)^2 = (1+(x.2.1^2+x.2.2^2))*(1+(y.2.1^2+y.2.2^2)) := by
      have a : x.1^2 = 1+(x.2.1^2+x.2.2^2) := by linear_combination xx
      have b : y.1^2 = 1+(y.2.1^2+y.2.2^2) := by linear_combination yy
      rw [mul_pow,a,b]
    nlinarith only [e,c,sq_nonneg x.2.1,sq_nonneg x.2.2,sq_nonneg y.2.1,sq_nonneg y.2.2]
  have := abs_lt_of_sq_lt_sq this (mul_pos hx hy).le
  linarith only [(abs_lt.mp this).2]

/-- The half-lengths leave only the right-angled hexagon. -/
theorem select {c x y z u w : ℝ} (apart : 1 ≤ |c|) (hu : 0 < u) (hw : 0 < w)
    (xu : x^2 = u^2+1) (yw : y^2 = w^2+1) (x₀ : 3.62 ≤ x) (x₁ : x ≤ 4.16)
    (y₀ : 3.62 ≤ y) (y₁ : y ≤ 4.16) (z₀ : 3.62 ≤ z) (z₁ : z ≤ 4.16)
    (t : (x*y-c*(u*w))^2 = z^2) : c*(u*w) = x*y+z ∧ 1 < c := by
  have p : 0 < u*w := mul_pos hu hw
  have xy : 13.1 ≤ x*y := by nlinarith only [x₀,y₀]
  have XY : x*y ≤ 17.4 := by nlinarith only [x₀,y₀,x₁,y₁]
  have low : 0.92*(x*y) ≤ u*w := by
    apply le_of_sq_le_sq _ p.le
    have a : 0.92*x^2 ≤ u^2 := by nlinarith only [xu,x₀]
    have b : 0.92*y^2 ≤ w^2 := by nlinarith only [yw,y₀]
    have := mul_le_mul a b (by positivity) (sq_nonneg u)
    nlinarith only [this]
  rcases le_abs.mp apart with h|h
  · have s : u*w ≤ c*(u*w) := by nlinarith only [h,p]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e|e
    · linarith only [s,e,low,XY,z₀]
    · have r : c*(u*w) = x*y+z := by linarith only [e]
      refine ⟨r,?_⟩
      have q : u*w < x*y := by
        apply lt_of_pow_lt_pow_left₀ 2 (by linarith only [xy])
        rw [mul_pow,mul_pow,xu,yw]; nlinarith only [sq_nonneg u,sq_nonneg w]
      by_contra k
      have : c*(u*w) ≤ u*w := by nlinarith only [not_lt.mp k,p]
      linarith only [r,q,this,z₀]
  · have s : c*(u*w) ≤ -(u*w) := by nlinarith only [h,p]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e|e <;> linarith only [s,e,xy,p,z₁,z₀]

/-- The hexagon in a frame at the foot of the common perpendicular. -/
theorem build {n₀ o s : Sp} {h k r c D R e : ℝ} (nn : lo n₀ n₀ = -1) (oo : lo o o = 1)
    (no : lo n₀ o = 0) (es : e*e = 1) (hs : s = (-e) • cr n₀ o) (op : 0 < o.1)
    (h0 : 0 < h) (k0 : 0 < k) (D0 : 0 < D) (R0 : 0 < R) (DD : D^2 = c^2-1)
    (RR : R^2 = cosh r^2-1) (rel : c*(sinh h*sinh k) = cosh h*cosh k+cosh r) :
    let n₁ := D • o - c • n₀
    let p := c • o - D • n₀
    let u := cosh h*sinh k*c-sinh h*cosh k
    let n₂ := (1/R) • ((sinh k*D*cosh h) • o - (sinh k*D*sinh h) • s - u • n₀)
    let T : Tile := ⟨![n₀,n₁,n₂],![s,far o s h,far p s k]⟩
    (∀ i, lo (T.cuff i) (T.cuff i) = -1) ∧ (∀ i, lo (T.seam i) (T.seam i) = -1) ∧
    (∀ i j, i.val+j.val ≠ 2 → lo (T.cuff i) (T.seam j) = 0) ∧
    (∀ i j, i.val+j.val = 2 → 0 < lo (T.cuff i) (T.seam j)) ∧
    lo s (far o s h) = cosh h ∧ lo s (far p s k) = cosh k ∧
    lo (far o s h) (far p s k) = cosh r ∧
    (∀ x, lo x x = 1 → 0 < x.1 → lo n₀ x = 0 →
      0 < lo n₁ x ∧ 0 < lo n₂ x ∧ 0 < lo (far p s k) x) ∧
    (∀ v, flip (far o s h) (flip s v) = roll n₀ (e*(2*h)) v) ∧
    (∀ v, flip (far p s k) (flip s v) = roll n₁ (-(e*(2*k))) v) ∧
    (∀ v, flip s (flip (far p s k) v) = roll n₁ (e*(2*k)) v) := by
  intro n₁ p u n₂ T
  have H := cosh_sq h
  have K := cosh_sq k
  have sh := sinh_pos_iff.mpr h0
  have sk := sinh_pos_iff.mpr k0
  have ch := cosh_pos h
  have ck := cosh_pos k
  have cr0 := cosh_pos r
  have R1 := R0.ne'
  have ss : lo s s = -1 := by
    rw [hs,lo_smul,lo_smul',cr_unit nn oo no]; linear_combination -es
  have os : lo o s = 0 := by rw [hs,lo_smul',cr_right,mul_zero]
  have ns : lo n₀ s = 0 := by rw [hs,lo_smul',cr_self,mul_zero]
  have on : lo o n₀ = 0 := by rw [lo_comm]; exact no
  have so : lo s o = 0 := by rw [lo_comm]; exact os
  have sn : lo s n₀ = 0 := by rw [lo_comm]; exact ns
  have norm : u^2-(sinh k*D)^2 = R^2 := by
    simp only [u,mul_pow,DD,RR]
    linear_combination (c*(sinh h*sinh k)-cosh h*cosh k+cosh r)*rel +
      (sinh k^2*c^2-cosh k^2)*H + 0*K - K
  have n1n1 : lo n₁ n₁ = -1 := by
    simp only [n₁,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,no,on]; linear_combination DD
  have pp : lo p p = 1 := by
    simp only [p,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,no,on]; linear_combination -DD
  have n1p : lo n₁ p = 0 := by
    simp only [p,n₁,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,no,on]; ring
  have hs' : s = (-(-e)) • cr n₁ p := by
    have : cr n₁ p = (D^2-c^2) • cr n₀ o := by ext <;> simp [cr,n₁,p] <;> ring
    rw [this,DD,hs]; module
  have es' : (-e)*(-e) = 1 := by linear_combination es
  have uu : lo n₂ n₂ = -1 := by
    simp only [n₂,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,ss,no,on,os,so,ns,sn]
    field_simp
    linear_combination -norm + (sinh k*D)^2*H
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> [exact nn; exact n1n1; exact uu]
  · intro i; fin_cases i
    · exact ss
    · simp only [T,far,p,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,ss,no,on,os,so,ns,sn,
        Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_zero]
      linear_combination -H
    · change lo (far p s k) (far p s k) = -1
      simp only [far,p,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,ss,no,on,os,so,ns,sn]
      linear_combination -K - sinh k^2*DD
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ne
      | (simp only [T,far,p,n₁,n₂,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val_zero,
          Matrix.cons_val_one,Matrix.cons_val,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,ss,no,on,os,
          so,ns,sn,u]; try ring)
  · intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | exact absurd eq (by decide)
      | skip
    · change 0 < lo n₀ (far p s k)
      simp only [far,p,lo_sub,lo_smul,lo_sub',lo_smul',nn,no,ns]
      have := mul_pos sk D0
      linarith only [this]
    · change 0 < lo n₁ (far o s h)
      simp only [far,n₁,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,no,on,os,ns]
      have := mul_pos sh D0
      linarith only [this]
    · change 0 < lo n₂ s
      simp only [n₂,lo_sub,lo_smul,os,ns,ss]
      have : 0 < 1/R*(sinh k*D*sinh h) := by positivity
      linarith only [this]
  · simp only [far,lo_sub',lo_smul',so,ss]; ring
  · simp only [far,p,lo_sub',lo_smul',so,ss,sn]; ring
  · simp only [far,p,lo_sub,lo_smul,lo_sub',lo_smul',nn,oo,ss,no,on,os,so,ns,sn]
    linear_combination rel
  · intro x xx xp nx
    have xo := upper_pos xx oo xp op
    have xn : lo x n₀ = 0 := by rw [lo_comm]; exact nx
    have g : lo x x = lo x o^2 - lo x s^2 := by
      have := congrArg (lo x) (expand nn oo no x)
      have q : lo x (cr n₀ o)^2 = lo x s^2 := by
        rw [hs,lo_smul']; linear_combination -(lo x (cr n₀ o))^2*es
      simp only [lo_sub',lo_smul',xn] at this
      linear_combination this - q
    rw [xx] at g
    have lt : |lo x s| < lo x o := abs_lt_of_sq_lt_sq (by linarith only [g]) xo.le
    have b := abs_lt.mp lt
    refine ⟨?_,?_,?_⟩
    · rw [lo_comm]
      simp only [n₁,lo_sub',lo_smul',xn]
      have := mul_pos D0 xo
      linarith only [this]
    · rw [lo_comm]
      simp only [n₂,lo_sub',lo_smul',xn,mul_zero,sub_zero]
      have q : sinh h < cosh h := sinh_lt_cosh h
      have : 0 < cosh h*lo x o-sinh h*lo x s := by nlinarith only [q,b.2,sh,xo]
      have : 0 < 1/R*(sinh k*D)*(cosh h*lo x o-sinh h*lo x s) := by positivity
      linarith only [this]
    · rw [lo_comm]
      simp only [far,p,lo_sub',lo_smul',xn,mul_zero,sub_zero]
      have q : cosh k < sinh k*c := by
        have a : sinh h < cosh h := sinh_lt_cosh h
        have : sinh h*cosh k < sinh h*(sinh k*c) := by nlinarith only [rel,a,ck,cr0]
        exact lt_of_mul_lt_mul_left this sh.le
      nlinarith only [q,b.2,ck,xo]
  · intro v; rw [hs]; exact (turn_roll nn oo no es h v).1
  · intro v
    have := (turn_roll n1n1 pp n1p es' k v).1
    rw [←hs'] at this
    rw [this]; congr 1; ring
  · intro v
    have := (turn_roll n1n1 pp n1p es' k v).2
    rw [←hs'] at this
    rw [this]; congr 1; ring

theorem build_tile {n₀ o s : Sp} {h k r c D R e : ℝ} (nn : lo n₀ n₀ = -1) (oo : lo o o = 1)
    (no : lo n₀ o = 0) (es : e*e = 1) (hs : s = (-e) • cr n₀ o) (op : 0 < o.1)
    (h0 : 0 < h) (k0 : 0 < k) (D0 : 0 < D) (R0 : 0 < R) (DD : D^2 = c^2-1)
    (RR : R^2 = cosh r^2-1) (rel : c*(sinh h*sinh k) = cosh h*cosh k+cosh r) :
    ∃ T : Tile, T.cuff 0 = n₀ ∧ T.cuff 1 = D • o - c • n₀ ∧ T.seam 0 = s ∧
    T.seam 1 = far o (T.seam 0) h ∧
    (∀ i, lo (T.cuff i) (T.cuff i) = -1) ∧ (∀ i, lo (T.seam i) (T.seam i) = -1) ∧
    (∀ i j, i.val+j.val ≠ 2 → lo (T.cuff i) (T.seam j) = 0) ∧
    (∀ i j, i.val+j.val = 2 → 0 < lo (T.cuff i) (T.seam j)) ∧
    lo (T.seam 0) (T.seam 1) = cosh h ∧ lo (T.seam 0) (T.seam 2) = cosh k ∧
    lo (T.seam 1) (T.seam 2) = cosh r ∧
    (∀ x, lo x x = 1 → 0 < x.1 → lo (T.cuff 0) x = 0 →
      0 < lo (T.cuff 1) x ∧ 0 < lo (T.cuff 2) x ∧ 0 < lo (T.seam 2) x) ∧
    (∀ v, flip (T.seam 1) (flip (T.seam 0) v) = roll n₀ (e*(2*h)) v) ∧
    (∀ v, flip (T.seam 2) (flip (T.seam 0) v) = roll (D • o - c • n₀) (-(e*(2*k))) v) ∧
    (∀ v, flip (T.seam 0) (flip (T.seam 2) v) = roll (D • o - c • n₀) (e*(2*k)) v) :=
  ⟨_,rfl,rfl,rfl,rfl,build nn oo no es hs op h0 k0 D0 R0 DD RR rel⟩

/-- Pants relation, disjoint axes and the length window give a hexagon. -/
theorem shape {n m q : Sp} {h k r a b f : ℝ} (nn : lo n n = -1) (mm : lo m m = -1)
    (qq : lo q q = -1) (h0 : 0 < h) (k0 : 0 < k) (aa : a*a = 1) (bb : b*b = 1) (ff : f*f = 1)
    (hh : 3.62 ≤ cosh h ∧ cosh h ≤ 4.16) (hk : 3.62 ≤ cosh k ∧ cosh k ≤ 4.16)
    (hr : 3.62 ≤ cosh r ∧ cosh r ≤ 4.16) (apart : 1 ≤ |lo n m|)
    (rel : ∀ v, roll n (a*(2*h)) (roll m (b*(2*k)) v) = roll q (f*(2*r)) v) :
    Nonempty (Shape n m q h k r a b) := by
  let N := a • n
  let M := b • m
  have NN : lo N N = -1 := by simp only [N,lo_smul,lo_smul',nn]; linear_combination -aa
  have MM : lo M M = -1 := by simp only [M,lo_smul,lo_smul',mm]; linear_combination -bb
  have rn (t : ℝ) (v) : roll N t v = roll n (a*t) v := roll_sign aa n t v
  have rm (t : ℝ) (v) : roll M t v = roll m (b*t) v := roll_sign bb m t v
  set c := lo N M with hc
  have ac : |c| = |lo n m| := by
    have u {s : ℝ} (ss : s*s = 1) : |s| = 1 := by
      rcases mul_self_eq_one_iff.mp ss with e|e <;> simp [e]
    simp only [hc,N,M,lo_smul,lo_smul',abs_mul,u aa,u bb,one_mul]
  have sq (t : ℝ) := cosh_sq t
  have trace : (cosh h*cosh k-c*(sinh h*sinh k))^2 = cosh r^2 := by
    have p := tr_two N M h k NN MM
    have e : (fun v => roll N (2*h) (roll M (2*k) v)) = roll (f • q) (2*r) := by
      funext v; rw [rm,rn,rel,roll_sign ff]
    rw [e,tr_roll _ _ (by simp only [lo_smul,lo_smul',qq]; linear_combination -ff)] at p
    linear_combination -p/4
  obtain ⟨side,c1⟩ := select (ac ▸ apart) (sinh_pos_iff.mpr h0) (sinh_pos_iff.mpr k0) (sq h) (sq k)
    hh.1 hh.2 hk.1 hk.2 hr.1 hr.2 trace
  have pos : 0 < c^2-1 := by nlinarith only [c1]
  let D := √(c^2-1)
  have D0 : 0 < D := sqrt_pos.mpr pos
  have DD : D^2 = c^2-1 := sq_sqrt pos.le
  have posR : 0 < cosh r^2-1 := by nlinarith only [hr.1]
  let R := √(cosh r^2-1)
  have R0 : 0 < R := sqrt_pos.mpr posR
  have RR : R^2 = cosh r^2-1 := sq_sqrt posR.le
  let w := (1/D) • (M + c • N)
  have MN : lo M N = c := lo_comm _ _
  have ww : lo w w = 1 := by
    simp only [w,lo_smul,lo_smul',lo_add,lo_add',NN,MM,MN,←hc]
    field_simp; linear_combination -DD
  have Nw : lo N w = 0 := by
    simp only [w,lo_smul',lo_add',NN,←hc]; ring
  have w1 : w.1 ≠ 0 := by
    intro z
    have := ww
    unfold lo at this
    rw [z] at this
    nlinarith only [this,sq_nonneg w.2.1,sq_nonneg w.2.2]
  obtain ⟨e,ee,ep⟩ : ∃ e : ℝ, e*e = 1 ∧ 0 < e*w.1 := by
    rcases lt_or_gt_of_ne w1 with z|z
    · exact ⟨-1,by norm_num,by linarith only [z]⟩
    · exact ⟨1,by norm_num,by linarith only [z]⟩
  have n0 : lo (e • N) (e • N) = -1 := by simp only [lo_smul,lo_smul',NN]; linear_combination -ee
  have oo : lo (e • w) (e • w) = 1 := by simp only [lo_smul,lo_smul',ww]; linear_combination ee
  have no : lo (e • N) (e • w) = 0 := by simp only [lo_smul,lo_smul',Nw]; ring
  obtain ⟨T,t₀,t₁,q₀,q₁,key⟩ := build_tile (h:=h) (k:=k) (r:=r) n0 oo no ee rfl (show 0 < (e • w).1 from ep)
    h0 k0 D0 R0 DD RR side
  have n1 : D • (e • w) - c • (e • N) = e • M := by
    have : D • w = M + c • N := by
      simp only [w,smul_smul,mul_one_div_cancel D0.ne',one_smul]
    rw [smul_comm D e,this]; module
  have face : 0 < lo (T.cuff 0) (T.cuff 1) := by
    rw [t₀,t₁,lo_sub',lo_smul',lo_smul' c,no,n0]; linarith only [c1]
  rw [n1] at key t₁
  obtain ⟨cu,su,sqr,opp,s₀,s₁,s₂,ah,r₀,r₁,r₂⟩ := key
  have back (t : ℝ) (v) (K : Sp) : roll (e • K) (e*t) v = roll K t v := by
    rw [roll_sign ee,←mul_assoc,ee,one_mul]
  have last := cu 2
  have orth₁ := sqr 2 1 (by decide)
  have orth₂ := sqr 2 2 (by decide)
  refine ⟨⟨T,e • w,e*a,by linear_combination ee*(a*a)+aa,t₀.trans (smul_smul e a n),⟨e*b,by linear_combination ee*(b*b)+bb,
    t₁.trans (smul_smul e b m)⟩,?_,face,oo,ep,t₀ ▸ no,?_,q₁,cu,su,sqr,opp,s₀,s₁,s₂,ah,
    fun v => ?_,fun v => ?_⟩⟩
  · have fix := fixed qq last (a:=f*(2*r)) ?_ ?_
    · rcases fix with g|g
      · exact ⟨1,by norm_num,by rw [one_smul]; exact g⟩
      · exact ⟨-1,by norm_num,by rw [neg_one_smul]; exact g⟩
    · have : cosh (f*(2*r)) = cosh (2*r) := by
        rcases mul_self_eq_one_iff.mp ff with g|g <;> simp [g]
      rw [this,cosh_two_mul,sinh_sq]; nlinarith only [hr.1]
    · rw [←rel,←rm,←rn,←back (2*k),←back (2*h),←r₂,←r₀,flip_twice (su 0),flip_fix orth₂,
        flip_fix orth₁]
  · rw [q₀,lo_smul,lo_comm,cr_right,mul_zero]
  · exact (r₀ v).trans ((back _ _ _).trans (rn _ _))
  · refine (r₁ v).trans ?_
    rw [show -(e*(2*k)) = e*(-(2*k)) by ring,back,rm]; congr 1; ring

#print axioms shape
end
end Klein.Hex
