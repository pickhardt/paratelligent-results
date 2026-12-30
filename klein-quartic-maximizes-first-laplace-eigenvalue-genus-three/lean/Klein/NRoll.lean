import NFamily

/-! # A right-angled hexagon from one relation
Two translations along disjoint lines whose product is a third
translation are the products of the reflections in the seams of a
hexagon. The half-lengths exclude the two other configurations. -/
namespace Klein.Hex
open Real
noncomputable section
set_option maxHeartbeats 1600000

/-- The Lorentz cross product. -/
def cr (u v : Sp) : Sp :=
  (u.2.1*v.2.2-u.2.2*v.2.1,u.1*v.2.2-u.2.2*v.1,-(u.1*v.2.1-u.2.1*v.1))

theorem lo_cr (u v w : Sp) : lo (cr u v) w = vol u v w := by unfold lo cr vol; ring

/-- Translation by a along the line with unit normal n. -/
def roll (n : Sp) (a : ℝ) (v : Sp) : Sp :=
  cosh a • v + ((cosh a-1)*lo v n) • n + sinh a • cr n v

theorem roll_neg (n : Sp) (a : ℝ) (v : Sp) : roll (-n) (-a) v = roll n a v := by
  ext <;> simp [roll,cr,lo] <;> ring

def tr (f : Sp → Sp) : ℝ := (f (1,0,0)).1+(f (0,1,0)).2.1+(f (0,0,1)).2.2

theorem tr_roll (n : Sp) (a : ℝ) (nn : lo n n = -1) : tr (roll n (2*a)) = 4*cosh a^2-1 := by
  have e : tr (roll n (2*a)) = 3*cosh (2*a)+(cosh (2*a)-1)*lo n n := by
    simp [tr,roll,cr,lo]; ring
  rw [e,nn,cosh_two_mul,sinh_sq]; ring

theorem tr_two (n m : Sp) (a b : ℝ) (nn : lo n n = -1) (mm : lo m m = -1) :
    tr (fun v => roll n (2*a) (roll m (2*b) v)) =
      4*(cosh a*cosh b-lo n m*(sinh a*sinh b))^2-1 := by
  have e : tr (fun v => roll n (2*a) (roll m (2*b) v)) =
      3*cosh (2*a)*cosh (2*b)+cosh (2*a)*(cosh (2*b)-1)*lo m m+
      (cosh (2*a)-1)*cosh (2*b)*lo n n+(cosh (2*a)-1)*(cosh (2*b)-1)*lo n m^2-
      2*sinh (2*a)*sinh (2*b)*lo n m := by
    simp [tr,roll,cr,lo]; ring
  rw [e,nn,mm,cosh_two_mul,cosh_two_mul,sinh_two_mul,sinh_two_mul]
  linear_combination (1+cosh b^2+cosh b^2*lo n m^2+sinh b^2-3*sinh b^2*lo n m^2-lo n m^2)*sinh_sq a +
    (2*cosh a^2*(1-lo n m^2)+2*lo n m^2)*sinh_sq b

/-- Every vector in the frame of a point and a normal through it. -/
theorem expand {n o : Sp} (nn : lo n n = -1) (oo : lo o o = 1) (no : lo n o = 0) (v : Sp) :
    v = lo v o • o - lo v (cr n o) • cr n o - lo v n • n := by
  have g : lo v (cr n o) • cr n o = (lo n n*lo o o-lo n o^2) • v
      - (lo v n*lo o o-lo v o*lo n o) • n - (lo v o*lo n n-lo v n*lo n o) • o := by
    ext <;> simp [lo,cr] <;> ring
  rw [g,nn,oo,no]; module

theorem cr_cr (n v : Sp) : cr n (cr n v) = lo n v • n - lo n n • v := by
  ext <;> simp [lo,cr] <;> ring

theorem lo_add (u v w : Sp) : lo (u+v) w = lo u w+lo v w := by simp [lo]; ring
theorem lo_sub (u v w : Sp) : lo (u-v) w = lo u w-lo v w := by simp [lo]; ring
theorem lo_smul (a : ℝ) (u w : Sp) : lo (a • u) w = a*lo u w := by simp [lo]; ring
theorem lo_add' (u v w : Sp) : lo w (u+v) = lo w u+lo w v := by simp [lo]; ring
theorem lo_sub' (u v w : Sp) : lo w (u-v) = lo w u-lo w v := by simp [lo]; ring
theorem lo_smul' (a : ℝ) (u w : Sp) : lo w (a • u) = a*lo w u := by simp [lo]; ring
theorem cr_self (n v : Sp) : lo n (cr n v) = 0 := by unfold lo cr; ring
theorem cr_right (n v : Sp) : lo v (cr n v) = 0 := by unfold lo cr; ring

theorem cr_unit {n o : Sp} (nn : lo n n = -1) (oo : lo o o = 1) (no : lo n o = 0) :
    lo (cr n o) (cr n o) = -1 := by
  have : lo (cr n o) (cr n o) = lo n n*lo o o-lo n o^2 := by unfold lo cr; ring
  rw [this,nn,oo,no]; ring

/-- The normal of the second seam. -/
def far (o s : Sp) (h : ℝ) : Sp := sinh h • o - cosh h • s

theorem turn_core {o c n v : Sp} {x y z e : ℝ} (hv : v = x • o - y • c - z • n)
    (vo : lo v o = x) (vc : lo v c = y) (vn : lo v n = z)
    (cc : lo c c = -1) (oc : lo o c = 0) (cv : cr n v = x • c - y • o)
    (ee : e*e = 1) (h : ℝ) :
    flip (far o ((-e) • c) h) (flip ((-e) • c) v) = roll n (e*(2*h)) v ∧
    flip ((-e) • c) (flip (far o ((-e) • c) h) v) = roll n (-(e*(2*h))) v := by
  have co : lo c o = 0 := by rw [lo_comm]; exact oc
  have q := cosh_sq h
  have d₁ : cosh (2*h) = 2*sinh h^2+1 := by rw [cosh_two_mul,q]; ring
  have d₂ := sinh_two_mul h
  rcases mul_self_eq_one_iff.mp ee with r|r <;> subst r <;> constructor <;>
    simp only [flip_eq,far,roll,cv,lo_add,lo_sub,lo_smul,lo_sub',lo_smul',vo,vc,vn,cc,oc,co,
      one_mul,neg_mul,neg_neg,cosh_neg,sinh_neg,d₁,d₂] <;>
    rw [hv] <;> match_scalars <;> ring_nf <;> (try rw [q]) <;> ring

/-- Two seam reflections make one translation along the cuff. -/
theorem turn_roll {n o : Sp} (nn : lo n n = -1) (oo : lo o o = 1) (no : lo n o = 0)
    {e : ℝ} (ee : e*e = 1) (h : ℝ) (v : Sp) :
    flip (far o ((-e) • cr n o) h) (flip ((-e) • cr n o) v) = roll n (e*(2*h)) v ∧
    flip ((-e) • cr n o) (flip (far o ((-e) • cr n o) h) v) = roll n (-(e*(2*h))) v := by
  refine turn_core (expand nn oo no v) rfl rfl rfl (cr_unit nn oo no) (cr_right n o) ?_ ee h
  conv_lhs => rw [expand nn oo no v]
  have : cr n (cr n o) = o := by rw [cr_cr,no,nn]; module
  have k : ∀ a b d : ℝ, ∀ u : Sp, cr n (a • o - b • u - d • n) = a • cr n o - b • cr n u := by
    intros; ext <;> simp [cr] <;> ring
  rw [k,this]
end
end Klein.Hex
