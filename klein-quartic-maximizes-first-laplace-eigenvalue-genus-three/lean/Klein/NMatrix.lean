import NLoop
import MGPanels

/-! # The covering group as two by two matrices
A vector (t,x,y) is the symmetric matrix with rows (t+x,y) and (y,t-x), and a
matrix A of determinant one acts by A S A^T. A translation along a line has an
explicit matrix, and a matrix is determined up to sign by its action. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Development Box.Spin
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- The identity matrix. -/
abbrev one2 : Mat := Klein.Pants.Weave.unit

def dt (A : Mat) : ℝ := A true true*A false false-A true false*A false true

/-- The image of a vector under a matrix. -/
def act (A : Mat) (v : Sp) : Sp :=
  let p := A true true^2*(v.1+v.2.1)+2*A true true*A true false*v.2.2+A true false^2*(v.1-v.2.1)
  let m := A false true^2*(v.1+v.2.1)+2*A false true*A false false*v.2.2+A false false^2*(v.1-v.2.1)
  ((p+m)/2,(p-m)/2,A true true*A false true*(v.1+v.2.1)+
    (A true true*A false false+A true false*A false true)*v.2.2+
    A true false*A false false*(v.1-v.2.1))

theorem act_mul (A B : Mat) (v : Sp) : act (Box.Spin.mul A B) v = act A (act B v) := by
  ext <;> simp only [act,Box.Spin.mul] <;> ring

theorem dt_mul (A B : Mat) : dt (Box.Spin.mul A B) = dt A*dt B := by
  simp only [dt,Box.Spin.mul]; ring

theorem act_unit (v : Sp) : act one2 v = v := by
  ext <;> simp [act,one2,Klein.Pants.Weave.unit]

theorem dt_unit : dt one2 = 1 := by simp [dt,one2,Klein.Pants.Weave.unit]

theorem act_lo {A : Mat} (d : dt A = 1) (u v : Sp) : lo (act A u) (act A v) = lo u v := by
  have e : lo (act A u) (act A v) = dt A^2*lo u v := by
    simp only [lo,act,dt]; ring
  rw [e,d]; ring

/-- The matrix of a translation. -/
def mroll (n : Sp) (a : ℝ) : Mat := fun u v =>
  if u then (if v then cosh (a/2)-sinh (a/2)*n.2.2 else sinh (a/2)*(n.2.1+n.1))
  else (if v then sinh (a/2)*(n.2.1-n.1) else cosh (a/2)+sinh (a/2)*n.2.2)

theorem dt_roll {n : Sp} (nn : lo n n = -1) (a : ℝ) : dt (mroll n a) = 1 := by
  simp only [dt,mroll,if_true,Bool.false_eq_true,if_false]
  simp only [lo] at nn
  linear_combination cosh_sq_sub_sinh_sq (a/2)+sinh (a/2)^2*nn

theorem act_roll {n : Sp} (nn : lo n n = -1) (a : ℝ) (v : Sp) : act (mroll n a) v = roll n a v := by
  have h₁ := cosh_sq_sub_sinh_sq (a/2)
  have c : cosh a = 1+2*sinh (a/2)^2 := by
    have := cosh_two_mul (a/2)
    rw [show 2*(a/2) = a by ring] at this
    linear_combination this+h₁
  have s : sinh a = 2*sinh (a/2)*cosh (a/2) := by
    have := sinh_two_mul (a/2)
    rwa [show 2*(a/2) = a by ring] at this
  have h₂ : n.1^2-n.2.1^2-n.2.2^2+1 = 0 := by simp only [lo] at nn; linear_combination nn
  set S := sinh (a/2)
  set K := cosh (a/2)
  obtain ⟨t,x,y⟩ := v
  have e₁ : (act (mroll n a) (t,x,y)).1 = (roll n a (t,x,y)).1 := by
    simp only [act,mroll,roll,c,s,cr,lo,Prod.fst_add,Prod.smul_fst,smul_eq_mul,if_true,
      Bool.false_eq_true,if_false]
    linear_combination t*h₁-S^2*t*h₂
  have e₂ : (act (mroll n a) (t,x,y)).2.1 = (roll n a (t,x,y)).2.1 := by
    simp only [act,mroll,roll,c,s,cr,lo,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,if_true,Bool.false_eq_true,if_false]
    linear_combination x*h₁-S^2*x*h₂
  have e₃ : (act (mroll n a) (t,x,y)).2.2 = (roll n a (t,x,y)).2.2 := by
    simp only [act,mroll,roll,c,s,cr,lo,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,if_true,Bool.false_eq_true,if_false]
    linear_combination y*h₁-S^2*y*h₂
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

/-- The inverse of a matrix of determinant one. -/
def inv2 (A : Mat) : Mat := fun u v =>
  if u then (if v then A false false else -A true false)
  else (if v then -A false true else A true true)

theorem inv2_left {A : Mat} (d : dt A = 1) : Box.Spin.mul (inv2 A) A = one2 := by
  funext u v
  cases u <;> cases v <;> simp [Box.Spin.mul,inv2,one2,Klein.Pants.Weave.unit] <;>
    simp only [dt] at d <;> first | ring1 | linear_combination d

theorem inv2_right {A : Mat} (d : dt A = 1) : Box.Spin.mul A (inv2 A) = one2 := by
  funext u v
  cases u <;> cases v <;> simp [Box.Spin.mul,inv2,one2,Klein.Pants.Weave.unit] <;>
    simp only [dt] at d <;> first | ring1 | linear_combination d

theorem dt_inv2 {A : Mat} (d : dt A = 1) : dt (inv2 A) = 1 := by
  simp only [dt,inv2,if_true,Bool.false_eq_true,if_false] at d ⊢; linear_combination d

theorem act_inv2 {A : Mat} (d : dt A = 1) (v : Sp) : act (inv2 A) (act A v) = v := by
  rw [←act_mul,inv2_left d,act_unit]

theorem trivial_act {A : Mat} (d : dt A = 1) (h : ∀ v, act A v = v) : PS A one2 := by
  have h₁ := h (1,1,0)
  have h₂ := h (1,-1,0)
  simp only [act,Prod.mk.injEq] at h₁ h₂
  simp only [dt] at d
  obtain ⟨a₁,a₂,_⟩ := h₁
  obtain ⟨b₁,b₂,_⟩ := h₂
  have p : A false true^2 = 0 := by linear_combination (a₁-a₂)/2
  have q : A true false^2 = 0 := by linear_combination (b₁+b₂)/2
  have p' := pow_eq_zero_iff two_ne_zero |>.mp p
  have q' := pow_eq_zero_iff two_ne_zero |>.mp q
  have r : A true true^2 = 1 := by linear_combination (a₁+a₂)/2
  rw [p',mul_zero,sub_zero] at d
  rcases mul_self_eq_one_iff.mp ((sq _).symm.trans r) with k|k
  · left; funext u v
    rw [k,one_mul] at d
    cases u <;> cases v <;> simp [one2,Klein.Pants.Weave.unit,p',q',k,d]
  · right; funext u v
    have d' : A false false = -1 := by rw [k] at d; linarith only [d]
    cases u <;> cases v <;> simp [one2,Klein.Pants.Weave.unit,p',q',k,d']

/-- Two matrices with the same action agree up to sign. -/
theorem same_act {A B : Mat} (a : dt A = 1) (b : dt B = 1) (h : ∀ v, act A v = act B v) : PS A B := by
  have k := trivial_act (A := Box.Spin.mul (inv2 B) A) (by rw [dt_mul,dt_inv2 b,a,one_mul])
    (fun v => by rw [act_mul,h,act_inv2 b])
  have := k.left B
  rwa [←assoc,inv2_right b,mleft,mright] at this

/-- Every translation is diagonal in a suitable frame. -/
theorem diagonalize {n : Sp} (nn : lo n n = -1) (a : ℝ) : ∃ F I : Mat,
    Box.Spin.mul I F = one2 ∧ Box.Spin.mul F I = one2 ∧
    Box.Spin.mul F (mroll n a) = Box.Spin.mul (diagonal a) F := by
  have dv : diagonal a = fun u v => if u then (if v then cosh (a/2)+sinh (a/2) else 0)
      else (if v then 0 else cosh (a/2)-sinh (a/2)) := by
    funext u v
    cases u <;> cases v <;> simp [diagonal,Box.Tetra.orientation]
    · ring
    · ring
  have fin (F : Mat) (d : dt F ≠ 0)
      (h : Box.Spin.mul F (mroll n a) = Box.Spin.mul (diagonal a) F) : ∃ F I : Mat,
      Box.Spin.mul I F = one2 ∧ Box.Spin.mul F I = one2 ∧
      Box.Spin.mul F (mroll n a) = Box.Spin.mul (diagonal a) F := by
    refine ⟨F,fun u v => (dt F)⁻¹*inv2 F u v,?_,?_,h⟩ <;> funext u v <;>
      cases u <;> cases v <;> simp [Box.Spin.mul,inv2,one2,Klein.Pants.Weave.unit] <;>
      field_simp <;> (try simp only [dt]) <;> ring
  obtain ⟨n₀,n₁,n₂⟩ := n
  simp only [lo] at nn
  by_cases z : n₂ = 1
  · subst z
    have pq : (n₁+n₀)*(n₁-n₀) = 0 := by linear_combination -nn
    refine fin (fun u v => if u then (if v then n₁-n₀ else 2) else (if v then -2 else n₁+n₀)) ?_ ?_
    · simp only [dt,if_true,Bool.false_eq_true,if_false]
      rw [show (n₁-n₀)*(n₁+n₀)-2*(-2) = 4 by linear_combination pq]; norm_num
    · funext u v
      cases u <;> cases v <;>
        simp only [Box.Spin.mul,mroll,dv,if_true,Bool.false_eq_true,if_false] <;>
        first | ring1 | linear_combination (sinh (a/2))*pq
  · refine fin (fun u v => if u then (if v then 1-n₂ else n₁+n₀) else (if v then -(n₁-n₀) else 1-n₂)) ?_ ?_
    · simp only [dt,if_true,Bool.false_eq_true,if_false]
      rw [show (1-n₂)*(1-n₂)-(n₁+n₀)*(-(n₁-n₀)) = 2*(1-n₂) by linear_combination -nn]
      exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm z))
    · funext u v
      cases u <;> cases v <;>
        simp only [Box.Spin.mul,mroll,dv,if_true,Bool.false_eq_true,if_false] <;>
        first
          | ring1
          | linear_combination (sinh (a/2))*nn
          | linear_combination -(sinh (a/2))*nn

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} (J : Frames a)

/-- Every covering motion is a translation by its length. -/
theorem motion_roll (g : D.Γ) : ∃ n : Sp, lo n n = -1 ∧ ∀ v, (J.T g).L v = roll n (D.length g) v := by
  obtain ⟨b,h⟩ := D.power g
  obtain ⟨A⟩ := axis J b (D.root g)
  have k (v : Sp) : (J.T g).L v = roll A.N (D.laps g*l (D.root g)) v := by
    have := A.deck (D.laps g) v
    rwa [←h] at this
  rw [D.period]
  have cast : ((D.laps g).natAbs : ℝ) = |(D.laps g : ℝ)| := by
    rw [Nat.cast_natAbs,Int.cast_abs]
  rw [cast]
  rcases abs_choice (D.laps g : ℝ) with e|e
  · exact ⟨A.N,A.unit,fun v => by rw [e]; exact k v⟩
  · refine ⟨-A.N,by rw [lo_neg,lo_neg',neg_neg]; exact A.unit,fun v => ?_⟩
    rw [e,k,show -A.N = (-1:ℝ) • A.N by module,roll_sign (by norm_num)]
    congr 1; ring

/-- The covering group acts by matrices, compatibly with the plane. -/
theorem matrices : ∃ M : Development.Action D, ∀ g, dt (M.R g) = 1 ∧ ∀ v, act (M.R g) v = (J.T g).L v := by
  choose n nn hn using motion_roll J
  let R := fun g => mroll (n g) (D.length g)
  have d (g : D.Γ) : dt (R g) = 1 := dt_roll (nn g) _
  have e (g : D.Γ) (v : Sp) : act (R g) v = (J.T g).L v := (act_roll (nn g) _ v).trans (hn g v).symm
  refine ⟨⟨R,same_act (d 1) dt_unit fun v => ?_,fun g h => same_act (d _) ?_ fun v => ?_,fun g => ?_⟩,
    fun g => ⟨d g,e g⟩⟩
  · rw [e,act_unit]; exact J.one v
  · rw [dt_mul,d,d,one_mul]
  · rw [e,act_mul,e,e]; exact J.mul g h v
  · obtain ⟨F,I,p,q,r⟩ := diagonalize (nn g) (D.length g)
    exact ⟨F,I,p,q,Or.inl r⟩

#print axioms matrices
end
end Klein.Pants.Weave.Paving.Joint
