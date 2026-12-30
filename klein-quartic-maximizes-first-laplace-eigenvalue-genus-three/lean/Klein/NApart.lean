import NAxis

/-! # Different lifts of short cuffs are far apart
The product of two deck translations is again a deck motion, so its
trace is at least that of the systole. For disjoint axes this gives a
lower bound for the distance between them. -/
namespace Klein.Hex
open Real
noncomputable section

/-- Two lines without a common point have normals of large product. -/
theorem meet {n m : Sp} (nn : lo n n = -1) (mm : lo m m = -1) (h : |lo n m| < 1) :
    ∃ v : Sp, lo v v = 1 ∧ 0 < v.1 ∧ lo n v = 0 ∧ lo m v = 0 := by
  have g : lo (cr n m) (cr n m) = 1-lo n m^2 := by
    have : lo (cr n m) (cr n m) = lo n n*lo m m-lo n m^2 := by unfold lo cr; ring
    rw [this,nn,mm]; ring
  have pos : 0 < 1-lo n m^2 := by
    have := abs_lt.mp h
    nlinarith only [this.1,this.2]
  let r := √(1-lo n m^2)
  have r0 : 0 < r := sqrt_pos.mpr pos
  have rr : r^2 = 1-lo n m^2 := sq_sqrt pos.le
  have x0 : (cr n m).1 ≠ 0 := by
    intro z
    have q := g ▸ pos
    unfold lo at q
    rw [z] at q
    nlinarith only [q,sq_nonneg (cr n m).2.1,sq_nonneg (cr n m).2.2]
  obtain ⟨e,ee,ep⟩ : ∃ e : ℝ, e*e = 1 ∧ 0 < e*(cr n m).1 := by
    rcases lt_or_gt_of_ne x0 with z|z
    · exact ⟨-1,by norm_num,by linarith only [z]⟩
    · exact ⟨1,by norm_num,by linarith only [z]⟩
  refine ⟨(e/r) • cr n m,?_,?_,?_,?_⟩
  · rw [lo_smul,lo_smul',g,←rr]; field_simp; linear_combination r^2*ee
  · change 0 < e/r*(cr n m).1
    rw [div_mul_eq_mul_div]; exact div_pos ep r0
  · rw [lo_smul',cr_self,mul_zero]
  · rw [lo_smul',cr_right,mul_zero]

/-- The analogue of select when only a lower bound for the trace is known. -/
theorem select_low {c x y z u w : ℝ} (apart : 1 ≤ c) (hu : 0 < u) (hw : 0 < w)
    (xu : x^2 = u^2+1) (yw : y^2 = w^2+1) (x₀ : 3.62 ≤ x) (x₁ : x ≤ 4.16)
    (y₀ : 3.62 ≤ y) (y₁ : y ≤ 4.16) (z₀ : 3.62 ≤ z)
    (t : (x*y-c*(u*w))^2 = z^2) : 1.22 ≤ c := by
  have p : 0 < u*w := mul_pos hu hw
  have xy : 13.1 ≤ x*y := by nlinarith only [x₀,y₀]
  have XY : x*y ≤ 17.4 := by nlinarith only [x₀,y₀,x₁,y₁]
  have low : 0.92*(x*y) ≤ u*w := by
    apply le_of_sq_le_sq _ p.le
    have a : 0.92*x^2 ≤ u^2 := by nlinarith only [xu,x₀]
    have b : 0.92*y^2 ≤ w^2 := by nlinarith only [yw,y₀]
    have := mul_le_mul a b (by positivity) (sq_nonneg u)
    nlinarith only [this]
  have s : u*w ≤ c*(u*w) := by nlinarith only [apart,p]
  have q : u*w ≤ x*y := by
    apply le_of_sq_le_sq _ (by linarith only [xy])
    rw [mul_pow,mul_pow,xu,yw]; nlinarith only [sq_nonneg u,sq_nonneg w]
  have Q : u*w ≤ 16.4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have a : u^2 ≤ 16.4 := by nlinarith only [xu,x₀,x₁]
    have b : w^2 ≤ 16.4 := by nlinarith only [yw,y₀,y₁]
    rw [mul_pow]
    nlinarith only [a,b,sq_nonneg u,sq_nonneg w]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e|e
  · linarith only [s,e,low,XY,z₀]
  · by_contra k
    have : c*(u*w) ≤ 1.22*(u*w) := by nlinarith only [not_le.mp k,p]
    linarith only [this,q,Q,e,z₀]

/-- An upper bound for the length of a seam. -/
theorem seam_short {c x y z u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (xu : x^2 = u^2+1) (yw : y^2 = w^2+1) (x₀ : 3.62 ≤ x) (y₀ : 3.62 ≤ y)
    (z₁ : z ≤ 4.16) (e : c*(u*w) = x*y+z) : c ≤ 1.44 := by
  have p : 0 < u*w := mul_pos hu hw
  have xy : 13.1 ≤ x*y := by nlinarith only [x₀,y₀]
  have low : 0.923*(x*y) ≤ u*w := by
    apply le_of_sq_le_sq _ p.le
    have a : 0.923*x^2 ≤ u^2 := by nlinarith only [xu,x₀]
    have b : 0.923*y^2 ≤ w^2 := by nlinarith only [yw,y₀]
    have := mul_le_mul a b (by positivity) (sq_nonneg u)
    nlinarith only [this]
  by_contra k
  have : 1.44*(u*w) ≤ c*(u*w) := by nlinarith only [not_le.mp k,p]
  linarith only [this,low,xy,e,z₁]

/-- Two future vectors have positive product. -/
theorem cone {x y v : Sp} (xx : 0 < lo x x) (yy : 0 < lo y y) (vv : lo v v = 1) (hv : 0 < v.1)
    (xv : 0 < lo x v) (yv : 0 < lo y v) : 0 < lo x y := by
  have up {z : Sp} (zz : 0 < lo z z) (zv : 0 < lo z v) :
      ∃ r : ℝ, 0 < r ∧ lo (r • z) (r • z) = 1 ∧ 0 < (r • z).1 := by
    let q := √(lo z z)
    have q0 : 0 < q := sqrt_pos.mpr zz
    have qq : q^2 = lo z z := sq_sqrt zz.le
    have one : lo ((1/q) • z) ((1/q) • z) = 1 := by
      rw [lo_smul,lo_smul',←qq]; field_simp; ring
    refine ⟨1/q,by positivity,one,?_⟩
    by_contra low
    have ne : ((1/q) • z).1 ≠ 0 := by
      intro h
      unfold lo at one
      rw [h] at one
      nlinarith only [one,sq_nonneg ((1/q) • z).2.1,sq_nonneg ((1/q) • z).2.2]
    have lt := (not_lt.mp low).lt_of_ne ne
    have bad := upper_pos (x := -((1/q) • z)) (by rw [lo_neg,lo_neg',one]; ring) vv
      (neg_pos.mpr lt) hv
    rw [lo_neg,lo_smul] at bad
    have good : 0 < 1/q*lo z v := by positivity
    linarith only [good,bad]
  obtain ⟨r,r0,r1,r2⟩ := up xx xv
  obtain ⟨s,s0,s1,s2⟩ := up yy yv
  have := upper_pos r1 s1 r2 s2
  rw [lo_smul,lo_smul'] at this
  by_contra neg
  have : r*(s*lo x y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos r0.le (mul_nonpos_of_nonneg_of_nonpos s0.le (not_lt.mp neg))
  linarith only [this,‹0 < r*(s*lo x y)›]

/-- A line between two others forces them apart. -/
theorem between {n m k v : Sp} (nn : lo n n = -1) (mm : lo m m = -1) (kk : lo k k = -1)
    (vv : lo v v = 1) (hv : 0 < v.1) (kv : lo k v = 0) (nv : 0 < lo n v) (mv : 0 < lo m v)
    (x : 1.22 ≤ lo k n) (y : lo k m ≤ -1.22) : 1.48 < lo n m := by
  have := cone (x := n + lo k n • k) (y := m + lo k m • k) (v := v) ?_ ?_ vv hv ?_ ?_
  · simp only [lo_add,lo_smul,lo_add',lo_smul',kk,lo_comm n k] at this
    nlinarith only [this,x,y]
  · simp only [lo_add,lo_smul,lo_add',lo_smul',kk,nn,lo_comm n k]; nlinarith only [x]
  · simp only [lo_add,lo_smul,lo_add',lo_smul',kk,mm,lo_comm m k]; nlinarith only [y]
  · rw [lo_add,lo_smul,kv]; linarith only [nv]
  · rw [lo_add,lo_smul,kv]; linarith only [mv]

/-- No separated line passes through a tile with short seams. -/
theorem Tile.Ok.empty {T : Tile} (ok : T.Ok) {k v : Sp} (kk : lo k k = -1) (vv : lo v v = 1)
    (hv : 0 < v.1) (kv : lo k v = 0) (inside : T.In v)
    (near : ∀ i j, i ≠ j → lo (T.cuff i) (T.cuff j) ≤ 1.44)
    (away : ∀ i, 1.22 ≤ |lo k (T.cuff i)|) : False := by
  have same (i j : Fin 3) (ij : i ≠ j) : ¬ (1.22 ≤ lo k (T.cuff i) ∧ lo k (T.cuff j) ≤ -1.22) := by
    rintro ⟨a,b⟩
    have := between (ok.cuff i) (ok.cuff j) kk vv hv kv (inside.1 i) (inside.1 j) a b
    linarith only [this,near i j ij]
  -- the point is a nonnegative combination of the cuff normals
  let b (j : Fin 3) := lo v (T.seam j)/lo (T.cuff (2-j)) (T.seam j)
  have opp (j : Fin 3) : 2.7 ≤ lo (T.cuff (2-j)) (T.seam j) := ok.high _ _ (by fin_cases j <;> rfl)
  have b0 (j) : 0 ≤ b j := div_nonneg (by rw [lo_comm]; exact inside.2 j) (by linarith only [opp j])
  have zero (i j) (h : i.val+j.val ≠ 2) := ok.square i j h
  let w := v - (b 0 • T.cuff 2 + b 1 • T.cuff 1 + b 2 • T.cuff 0)
  have w₀ : lo w (T.seam 0) = 0 := by
    have h : lo (T.cuff 2) (T.seam 0) ≠ 0 := by have := opp 0; intro z; change 2.7 ≤ lo (T.cuff 2) _ at this; linarith
    simp only [w,lo_sub,lo_add,lo_smul,zero 1 0 (by decide),zero 0 0 (by decide)]
    change lo v (T.seam 0) - (lo v (T.seam 0)/lo (T.cuff 2) (T.seam 0)*lo (T.cuff 2) (T.seam 0)+_+_) = 0
    rw [div_mul_cancel₀ _ h]; ring
  have w₁ : lo w (T.seam 1) = 0 := by
    have h : lo (T.cuff 1) (T.seam 1) ≠ 0 := by have := opp 1; intro z; change 2.7 ≤ lo (T.cuff 1) _ at this; linarith
    simp only [w,lo_sub,lo_add,lo_smul,zero 2 1 (by decide),zero 0 1 (by decide)]
    change lo v (T.seam 1) - (_+lo v (T.seam 1)/lo (T.cuff 1) (T.seam 1)*lo (T.cuff 1) (T.seam 1)+_) = 0
    rw [div_mul_cancel₀ _ h]; ring
  have w₂ : lo w (T.seam 2) = 0 := by
    have h : lo (T.cuff 0) (T.seam 2) ≠ 0 := by have := opp 2; intro z; change 2.7 ≤ lo (T.cuff 0) _ at this; linarith
    simp only [w,lo_sub,lo_add,lo_smul,zero 2 2 (by decide),zero 1 2 (by decide)]
    change lo v (T.seam 2) - (_+_+lo v (T.seam 2)/lo (T.cuff 0) (T.seam 2)*lo (T.cuff 0) (T.seam 2)) = 0
    rw [div_mul_cancel₀ _ h]; ring
  have full (u₀ u₁ u₂ z : Sp) : vol u₀ u₁ u₂ • z =
      lo z u₀ • cr u₁ u₂ + lo z u₁ • cr u₂ u₀ + lo z u₂ • cr u₀ u₁ := by
    ext <;> simp [vol,lo,cr] <;> ring
  have nz : vol (T.seam 0) (T.seam 1) (T.seam 2) ≠ 0 := by
    intro z
    have g := vol_mul (T.seam 0) (T.seam 1) (T.seam 2) (T.seam 0) (T.seam 1) (T.seam 2)
    rw [z,lo_comm (T.seam 1) (T.seam 0),lo_comm (T.seam 2) (T.seam 0),lo_comm (T.seam 2) (T.seam 1),
      ok.seam,ok.seam,ok.seam] at g
    have a := ok.wide 0 1 (by decide)
    have c := ok.wide 0 2 (by decide)
    have d := ok.wide 1 2 (by decide)
    have : 0 < lo (T.seam 0) (T.seam 1)*lo (T.seam 0) (T.seam 2)*lo (T.seam 1) (T.seam 2) := by positivity
    nlinarith only [g,a,c,d,this]
  have wz : w = 0 := by
    have := full (T.seam 0) (T.seam 1) (T.seam 2) w
    rw [w₀,w₁,w₂] at this
    simp only [zero_smul,add_zero] at this
    exact (smul_eq_zero.mp this).resolve_left nz
  have ev : v = b 0 • T.cuff 2 + b 1 • T.cuff 1 + b 2 • T.cuff 0 := sub_eq_zero.mp wz
  have sum : b 0*lo k (T.cuff 2)+b 1*lo k (T.cuff 1)+b 2*lo k (T.cuff 0) = 0 := by
    have := kv
    rw [ev] at this
    simpa only [lo_add',lo_smul'] using this
  have some : 0 < b 0+b 1+b 2 := by
    by_contra h
    have e₀ : b 0 = 0 := by linarith only [b0 0,b0 1,b0 2,h]
    have e₁ : b 1 = 0 := by linarith only [b0 0,b0 1,b0 2,h]
    have e₂ : b 2 = 0 := by linarith only [b0 0,b0 1,b0 2,h]
    rw [e₀,e₁,e₂] at ev
    rw [ev] at vv
    simp [lo] at vv
  have s (i) := le_abs.mp (away i)
  rcases s 0 with p|p
  · have q₁ : 1.22 ≤ lo k (T.cuff 1) := (s 1).resolve_right fun h => same 0 1 (by decide) ⟨p,by linarith only [h]⟩
    have q₂ : 1.22 ≤ lo k (T.cuff 2) := (s 2).resolve_right fun h => same 0 2 (by decide) ⟨p,by linarith only [h]⟩
    nlinarith only [sum,some,mul_le_mul_of_nonneg_left p (b0 2),mul_le_mul_of_nonneg_left q₁ (b0 1),
      mul_le_mul_of_nonneg_left q₂ (b0 0)]
  · have q₁ : 1.22 ≤ -lo k (T.cuff 1) := (s 1).resolve_left fun h => same 1 0 (by decide) ⟨h,by linarith only [p]⟩
    have q₂ : 1.22 ≤ -lo k (T.cuff 2) := (s 2).resolve_left fun h => same 2 0 (by decide) ⟨h,by linarith only [p]⟩
    nlinarith only [sum,some,mul_le_mul_of_nonneg_left p (b0 2),mul_le_mul_of_nonneg_left q₁ (b0 1),
      mul_le_mul_of_nonneg_left q₂ (b0 0)]

#print axioms Tile.Ok.empty
end
end Klein.Hex
