import NFrames
import NSeparate

/-! # A pair of pants from three inward normals
The feet, the seams and the three boundary translations are explicit in the
three unit normals. Their determinant is the handedness of the hexagon. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem lo_crs (u v w : Sp) : lo (cr u v) (cr u w) = lo u u*lo v w-lo u w*lo v u := by
  simp only [lo,cr]; ring

theorem vol_sq (x n z : Sp) : vol x n z^2 =
    lo x x*lo n n*lo z z+2*lo x n*lo n z*lo x z-lo x x*lo n z^2-lo n n*lo x z^2-lo z z*lo x n^2 := by
  simp only [lo,vol]; ring

/-- The unit vector through the feet, from the normal n towards x. -/
def leg (x n : Sp) : Sp := (√(lo x n^2-1))⁻¹ • (x+lo x n • n)

variable {x n z : Sp}

theorem root (h : 1 < lo x n) : 0 < √(lo x n^2-1) ∧ √(lo x n^2-1)*√(lo x n^2-1) = lo x n^2-1 := by
  have p : 0 < lo x n^2-1 := by nlinarith only [h]
  exact ⟨Real.sqrt_pos.mpr p,Real.mul_self_sqrt p.le⟩

theorem leg_on (nn : lo n n = -1) : lo n (leg x n) = 0 := by
  simp only [leg,lo_smul',lo_add',nn,lo_comm n x]; ring

theorem leg_unit (xx : lo x x = -1) (nn : lo n n = -1) (h : 1 < lo x n) : lo (leg x n) (leg x n) = 1 := by
  obtain ⟨p,q⟩ := root h
  simp only [leg,lo_smul,lo_smul',lo_add,lo_add',xx,nn,lo_comm n x]
  set r := √(lo x n^2-1)
  have : r⁻¹*(r⁻¹*(r*r)) = 1 := by field_simp
  rw [q] at this; linear_combination this

theorem leg_spot (xx : lo x x = -1) (nn : lo n n = -1) (h : 1 < lo x n) (y : Sky)
    (h₂ : 0 ≤ lo n y.val) (h₃ : 0 < lo x y.val+lo n y.val) : Spot (leg x n) n where
  point := leg_unit xx nn h
  unit := nn
  on := leg_on nn
  up := by
    refine time_pos y (by rw [leg_unit xx nn h]; exact one_pos) ?_
    rw [lo_comm]
    simp only [leg,lo_smul,lo_add]
    refine mul_pos (inv_pos.mpr (root h).1) ?_
    nlinarith only [h₂,h₃,mul_nonneg (sub_nonneg.mpr h.le) h₂]

/-- The common perpendicular, read from its other end. -/
theorem cross_over (h : 1 < lo x n) :
    ∃ w, 0 ≤ w ∧ cosh w = lo x n ∧ leg n x = cosh w • leg x n-sinh w • n ∧
      x = sinh w • leg x n-cosh w • n := by
  obtain ⟨p,q⟩ := root h
  have s : sinh (arsinh (√(lo x n^2-1))) = √(lo x n^2-1) := sinh_arsinh _
  have c : cosh (arsinh (√(lo x n^2-1))) = lo x n := by
    have := cosh_sq (arsinh (√(lo x n^2-1)))
    rw [s,sq (√_),q] at this
    exact (sq_eq_sq₀ (cosh_pos _).le (by linarith only [h])).mp (by linear_combination this)
  refine ⟨arsinh (√(lo x n^2-1)),arsinh_nonneg_iff.mpr p.le,c,?_,?_⟩
  · rw [s,c]
    simp only [leg,lo_comm n x]
    set r := √(lo x n^2-1)
    have e : r = r⁻¹*(lo x n^2-1) := by rw [←q]; field_simp
    have e' : r • n = (r⁻¹*(lo x n^2-1)) • n := by rw [←e]
    rw [e']; module
  · rw [s,c]
    simp only [leg]
    rw [smul_smul,mul_inv_cancel₀ p.ne']; module

/-- The half-turn along one cuff from its first foot to its second foot. -/
theorem half (xx : lo x x = -1) (nn : lo n n = -1) (zz : lo z z = -1) (hx : 1 < lo x n)
    (hz : 1 < lo z n) {h : ℝ} (h₀ : 0 < h) (V : vol x n z < 0)
    (len : lo x z+lo x n*lo z n = cosh h*(√(lo x n^2-1)*√(lo z n^2-1))) :
    leg z n = roll n (-h) (leg x n) := by
  obtain ⟨p,p'⟩ := root hx
  obtain ⟨q,q'⟩ := root hz
  have c : lo (leg z n) (leg x n) = cosh h := by
    have : lo (leg z n) (leg x n) = (√(lo z n^2-1))⁻¹*((√(lo x n^2-1))⁻¹*(lo x z+lo x n*lo z n)) := by
      simp only [leg,lo_smul,lo_smul',lo_add,lo_add',nn,lo_comm n x,lo_comm z x]; ring
    rw [this,len]
    calc _ = cosh h*((√(lo z n^2-1))⁻¹*√(lo z n^2-1))*((√(lo x n^2-1))⁻¹*√(lo x n^2-1)) := by ring
      _ = cosh h := by rw [inv_mul_cancel₀ q.ne',inv_mul_cancel₀ p.ne']; ring
  have v : vol n (leg x n) (leg z n) = (√(lo z n^2-1))⁻¹*((√(lo x n^2-1))⁻¹*(-vol x n z)) := by
    simp only [leg,vol,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]; ring
  have v₀ : 0 < vol n (leg x n) (leg z n) := by
    rw [v]; exact mul_pos (inv_pos.mpr q) (mul_pos (inv_pos.mpr p) (neg_pos.mpr V))
  have g := vol_sq n (leg x n) (leg z n)
  rw [nn,leg_unit xx nn hx,leg_unit zz nn hz,leg_on nn,leg_on nn,lo_comm (leg x n),c] at g
  have w : vol n (leg x n) (leg z n) = sinh h :=
    (sq_eq_sq₀ v₀.le (sinh_pos_iff.mpr h₀).le).mp (by linear_combination g+cosh_sq h)
  have ex := Hex.expand nn (leg_unit xx nn hx) (leg_on nn) (leg z n)
  rw [c,lo_comm _ (cr n _),lo_cr,w,lo_comm (leg z n) n,leg_on nn] at ex
  rw [ex,roll,cosh_neg,sinh_neg,lo_comm (leg x n) n,leg_on nn]; module

theorem flip_neg (s v : Sp) : Hex.flip (-s) v = Hex.flip s v := by
  simp only [flip_eq,lo_neg']; module

/-- The boundary translation is the product of the two seam reflections. -/
theorem boundary (xx : lo x x = -1) (nn : lo n n = -1) (hx : 1 < lo x n) {h : ℝ}
    (e : leg z n = roll n (-h) (leg x n)) (v : Sp) :
    Hex.flip (cr n (leg z n)) (Hex.flip (cr n (leg x n)) v) = roll n (-(2*h)) v := by
  have t := (turn_roll nn (leg_unit xx nn hx) (leg_on nn) (e := -1) (by norm_num) h v).1
  have s : Hex.far (leg x n) ((- -1 : ℝ) • cr n (leg x n)) h = -cr n (leg z n) := by
    have q : cr n (leg z n) = cosh h • cr n (leg x n)-sinh h • cr n (cr n (leg x n)) := by
      rw [e,roll,cosh_neg,sinh_neg,lo_comm (leg x n) n,leg_on nn]
      ext <;> simp [cr] <;> ring
    rw [q,cr_cr,leg_on nn,nn,Hex.far]; module
  rw [s,flip_neg,neg_neg,one_smul] at t
  rw [t]; congr 1; ring

theorem same_seam (x n : Sp) :
    cr x (leg n x) = -cr n (leg x n) := by
  have e : cr n x = -cr x n := by ext <;> simp [cr] <;> ring
  have f (u v : Sp) : cr u (leg v u) = (√(lo v u^2-1))⁻¹ • cr u v := by
    simp only [leg]; ext <;> simp [cr] <;> ring
  rw [f,f,e,lo_comm n x]; module

/-- Reflecting the third normal in the first seam reverses the handedness. -/
theorem mirror (xx : lo x x = -1) (nn : lo n n = -1) (h : 1 < lo x n) :
    let s := cr n (leg x n)
    lo s s = -1 ∧ lo x s = 0 ∧ lo n s = 0 ∧ vol x n (Hex.flip s z) = -vol x n z := by
  intro s
  have r := root h
  have es : s = (-(√(lo x n^2-1))⁻¹) • cr x n := by
    simp only [s,leg]; ext <;> simp [cr] <;> ring
  have ss : lo s s = -1 := cr_unit nn (leg_unit xx nn h) (leg_on nn)
  refine ⟨ss,?_,cr_self _ _,?_⟩
  · rw [es,lo_smul']
    have : lo x (cr x n) = 0 := cr_self _ _
    rw [this,mul_zero]
  · set t := (√(lo x n^2-1))⁻¹
    have tt : t*t*(lo x n^2-1) = 1 := by rw [←r.2]; simp only [t]; have := r.1.ne'; field_simp
    have a : lo (cr x n) (cr x n) = 1-lo x n^2 := by rw [lo_crs,xx,nn,lo_comm n x]; ring
    have b : lo z s = -t*vol x n z := by rw [es,lo_smul',lo_comm,lo_cr]
    have c : vol x n s = t*(lo x n^2-1) := by
      rw [←lo_cr,es,lo_smul',a]; ring
    have d : vol x n (Hex.flip s z) = vol x n z+2*lo z s*vol x n s := by
      rw [flip_eq]; simp only [vol,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
    rw [d,b,c]; linear_combination (-2*vol x n z)*tt

/-- A vector orthogonal to two normals is a multiple of their product. -/
theorem parallel {S : Sp} (xx : lo x x = -1) (nn : lo n n = -1) (h : 1 < |lo x n|)
    (hx : lo x S = 0) (hn : lo n S = 0) : S = (lo S (cr x n)/(1-lo x n^2)) • cr x n := by
  have g : lo S (cr x n) • cr x n = (lo x x*lo n n-lo x n^2) • S
      - (lo S x*lo n n-lo S n*lo x n) • x - (lo S n*lo x x-lo S x*lo x n) • n := by
    ext <;> simp [lo,cr] <;> ring
  have p : 1-lo x n^2 ≠ 0 := by
    have : 1 < lo x n^2 := by rw [←sq_abs]; nlinarith only [h]
    linarith only [this]
  rw [lo_comm S x,lo_comm S n,hx,hn,xx,nn] at g
  rw [div_eq_inv_mul,mul_smul,g,show ((-1:ℝ)*(-1)-lo x n^2) = 1-lo x n^2 by ring]
  simp only [zero_mul,sub_zero,zero_smul]
  rw [smul_smul,inv_mul_cancel₀ p,one_smul]

theorem flip_par {S T : Sp} {k : ℝ} (ss : lo S S = -1) (tt : lo T T = -1) (h : S = k • T) (v : Sp) :
    Hex.flip S v = Hex.flip T v := by
  have : k*k = 1 := by rw [h,lo_smul,lo_smul',tt] at ss; linear_combination -ss
  rcases mul_self_eq_one_iff.mp this with r|r
  · rw [h,r,one_smul]
  · rw [h,r,show (-1:ℝ) • T = -T by module,flip_neg]

/-- The seams force all three normals to face each other. -/
theorem facing {S₀ S₁ S₂ : Sp} (xx : lo x x = -1) (nn : lo n n = -1) (zz : lo z z = -1)
    (h₀ : 1.22 ≤ |lo x n|) (h₁ : 1.22 ≤ |lo x z|) (h₂ : 1.22 ≤ |lo n z|) (f : 0 < lo x n)
    (a₀ : lo x S₀ = 0) (a₁ : lo n S₀ = 0) (a₂ : 0 < lo z S₀)
    (b₀ : lo x S₁ = 0) (b₁ : lo z S₁ = 0) (b₂ : 0 < lo n S₁)
    (d₀ : lo n S₂ = 0) (d₁ : lo z S₂ = 0) (d₂ : 0 < lo x S₂)
    (p₀ : 0 < lo S₀ S₁) (p₁ : 0 < lo S₀ S₂) (p₂ : 0 < lo S₁ S₂) :
    1 < lo x n ∧ 1 < lo x z ∧ 1 < lo n z ∧ vol x n z ≠ 0 := by
  have big {t : ℝ} (h : 1.22 ≤ |t|) : 1 < |t| := by linarith only [h]
  have e₀ := parallel xx nn (big h₀) a₀ a₁
  have e₁ := parallel xx zz (big h₁) b₀ b₁
  have e₂ := parallel nn zz (big h₂) d₀ d₁
  set r := lo S₀ (cr x n)/(1-lo x n^2)
  set s := lo S₁ (cr x z)/(1-lo x z^2)
  set t := lo S₂ (cr n z)/(1-lo n z^2)
  set V := vol x n z
  have i₀ : lo z S₀ = r*V := by rw [e₀,lo_smul',lo_comm,lo_cr]
  have i₁ : lo n S₁ = -(s*V) := by
    rw [e₁,lo_smul',lo_comm,lo_cr]; simp only [V,vol]; ring
  have i₂ : lo x S₂ = t*V := by
    rw [e₂,lo_smul',lo_comm,lo_cr]; simp only [V,vol]; ring
  rw [i₀] at a₂; rw [i₁] at b₂; rw [i₂] at d₂
  have V₀ : V ≠ 0 := by rintro h; rw [h,mul_zero] at a₂; exact lt_irrefl _ a₂
  have vv : 0 < V^2 := by positivity
  have rs : 0 < -(r*s) := by
    have := mul_pos a₂ b₂
    by_contra k; nlinarith only [this,vv,not_lt.mp k]
  have rt : 0 < r*t := by
    have := mul_pos a₂ d₂
    by_contra k; nlinarith only [this,vv,not_lt.mp k]
  have st : 0 < -(s*t) := by
    have := mul_pos b₂ d₂
    by_contra k; nlinarith only [this,vv,not_lt.mp k]
  have q₀ : lo S₀ S₁ = -(r*s)*(lo n z+lo x z*lo x n) := by
    rw [e₀,e₁,lo_smul,lo_smul',lo_crs,xx,lo_comm n x]; ring
  have q₁ : lo S₀ S₂ = r*t*(lo x z+lo n z*lo x n) := by
    have c : cr x n = -cr n x := by ext <;> simp [cr] <;> ring
    rw [e₀,e₂,lo_smul,lo_smul',c,Hex.lo_neg,lo_crs,nn]; ring
  have q₂ : lo S₁ S₂ = -(s*t)*(lo x n+lo x z*lo n z) := by
    have c : cr x z = -cr z x := by ext <;> simp [cr] <;> ring
    have c' : cr n z = -cr z n := by ext <;> simp [cr] <;> ring
    rw [e₁,e₂,lo_smul,lo_smul',c,c',Hex.lo_neg,Hex.lo_neg',lo_crs,zz,lo_comm z n]; ring
  rw [q₀] at p₀; rw [q₁] at p₁; rw [q₂] at p₂
  have u₀ := (pos_iff_pos_of_mul_pos p₀).mp rs
  have u₁ := (pos_iff_pos_of_mul_pos p₁).mp rt
  have u₂ := (pos_iff_pos_of_mul_pos p₂).mp st
  rw [abs_of_pos f] at h₀
  rcases le_abs.mp h₁ with k₁|k₁ <;> rcases le_abs.mp h₂ with k₂|k₂
  · exact ⟨by linarith only [h₀],by linarith only [k₁],by linarith only [k₂],V₀⟩
  · nlinarith only [u₁,u₂,u₀,k₁,k₂,h₀,mul_le_mul_of_nonneg_right k₂ f.le,
      mul_le_mul_of_nonneg_right k₂ (show 0 ≤ lo x z by linarith only [k₁])]
  · nlinarith only [u₁,u₂,u₀,k₁,k₂,h₀,mul_le_mul_of_nonneg_right k₁ f.le,
      mul_le_mul_of_nonneg_right k₁ (show 0 ≤ lo n z by linarith only [k₂])]
  · nlinarith only [u₁,k₁,k₂,mul_pos (show 0 < -lo n z by linarith only [k₂]) f]

/-- The length of a side in terms of the normals. -/
theorem side_length {S S' : Sp} {h : ℝ} (xx : lo x x = -1) (nn : lo n n = -1) (zz : lo z z = -1)
    (hx : 1 < lo x n) (hz : 1 < lo z n) (hxz : 1 < lo x z) (ss : lo S S = -1) (ss' : lo S' S' = -1)
    (a : lo x S = 0) (b : lo n S = 0) (a' : lo z S' = 0) (b' : lo n S' = 0) (e : lo S S' = cosh h) :
    lo x z+lo x n*lo z n = cosh h*(√(lo x n^2-1)*√(lo z n^2-1)) := by
  obtain ⟨p,p'⟩ := root hx
  obtain ⟨q,q'⟩ := root hz
  have sq {x S : Sp} (xx : lo x x = -1) (hx : 1 < lo x n) (ss : lo S S = -1) (a : lo x S = 0)
      (b : lo n S = 0) : ∃ k, S = k • cr x n ∧ (k*√(lo x n^2-1))*(k*√(lo x n^2-1)) = 1 := by
    refine ⟨_,parallel xx nn (hx.trans_le (le_abs_self _)) a b,?_⟩
    have e := parallel xx nn (hx.trans_le (le_abs_self _)) a b
    set k := lo S (cr x n)/(1-lo x n^2)
    rw [e,lo_smul,lo_smul',lo_crs,xx,nn,lo_comm n x] at ss
    linear_combination -ss+k*k*(root hx).2
  obtain ⟨k,ek,kk⟩ := sq xx hx ss a b
  obtain ⟨m,em,mm⟩ := sq zz hz ss' a' b'
  have c (u : Sp) : cr u n = -cr n u := by ext <;> simp [cr] <;> ring
  have v : lo S S' = -(k*m)*(lo x z+lo x n*lo z n) := by
    rw [ek,em,lo_smul,lo_smul',c x,c z,Hex.lo_neg,Hex.lo_neg',lo_crs,nn,lo_comm n z]; ring
  rw [e] at v
  set r := √(lo x n^2-1)
  set s := √(lo z n^2-1)
  have E : 0 < lo x z+lo x n*lo z n := by nlinarith only [hx,hz,hxz]
  have km : 0 < -(k*m) := by
    have := cosh_pos h
    rw [v] at this
    exact (pos_iff_pos_of_mul_pos this).mpr E
  have one : (-(k*m)*(r*s))*(-(k*m)*(r*s)) = 1 := by linear_combination kk*(m*s*(m*s))+mm
  have one' : -(k*m)*(r*s) = 1 := by
    rcases mul_self_eq_one_iff.mp one with h|h
    · exact h
    · have := mul_pos km (mul_pos p q); linarith only [h,this]
  rw [v]; linear_combination -(lo x z+lo x n*lo z n)*one'

#print axioms facing
#print axioms side_length
#print axioms half
#print axioms boundary
#print axioms mirror
end
end Klein.Pants.Weave.Paving.Joint
