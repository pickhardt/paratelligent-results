import NMatrix

/-! # Panels from points and normals
A frame is a point of a line with the unit normal of that line. The matrix
equations of a circuit say that one moves along a cuff by the turn, then
along a common perpendicular to the next cuff. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Development Box.Spin Strip Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem act_add (A : Mat) (u v : Sp) : act A (u+v) = act A u+act A v := by
  ext <;> simp only [act,Prod.fst_add,Prod.snd_add] <;> ring
theorem act_smul (A : Mat) (c : ℝ) (v : Sp) : act A (c • v) = c • act A v := by
  ext <;> simp only [act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
theorem act_cr {A : Mat} (d : dt A = 1) (u v : Sp) : cr (act A u) (act A v) = act A (cr u v) := by
  have e : cr (act A u) (act A v) = dt A • act A (cr u v) := by
    ext <;> simp only [act,cr,dt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [e,d,one_smul]
theorem act_rolls {A : Mat} (d : dt A = 1) (n v : Sp) (t : ℝ) :
    act A (roll n t v) = roll (act A n) t (act A v) := by
  simp only [roll,act_add,act_smul,act_cr d,act_lo d]

structure Spot (o n : Sp) : Prop where
  point : lo o o = 1
  up : 0 < o.1
  unit : lo n n = -1
  on : lo n o = 0

def e₀ : Sp := (1,0,0)
def e₂ : Sp := (0,0,-1)

/-- A matrix placing the frame in standard position. -/
theorem place {o n : Sp} (h : Spot o n) : ∃ F : Mat, dt F = 1 ∧ act F o = e₀ ∧ act F n = e₂ := by
  obtain ⟨F,d,ho⟩ : ∃ F : Mat, dt F = 1 ∧ act F o = e₀ := by
    obtain ⟨p,q,r⟩ := o
    have hp := h.point
    have up : 0 < p := h.up
    simp only [lo] at hp
    have pos : 0 < 2*p+2 := by linarith only [up]
    let s := √(2*p+2)
    have s₀ : s ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
    have ss : s*s = 2*p+2 := Real.mul_self_sqrt pos.le
    have ss' : s⁻¹*s⁻¹*(2*p+2) = 1 := by rw [←ss]; field_simp
    refine ⟨fun u v => s⁻¹*(if u then (if v then p-q+1 else -r) else (if v then -r else p+q+1)),?_,?_⟩
    · simp only [dt,if_true,Bool.false_eq_true,if_false]
      linear_combination ss'+s⁻¹*s⁻¹*hp
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [act,e₀,if_true,Bool.false_eq_true,if_false]
      · linear_combination ss'+s⁻¹*s⁻¹*(p+2)*hp
      · linear_combination -s⁻¹*s⁻¹*q*hp
      · linear_combination -s⁻¹*s⁻¹*r*hp
  have m₁ : lo (act F n) (act F n) = -1 := by rw [act_lo d]; exact h.unit
  have m₂ : lo (act F n) e₀ = 0 := by rw [←ho,act_lo d]; exact h.on
  rcases hm : act F n with ⟨x,y,z⟩
  rw [hm] at m₁ m₂
  have x₀ : x = 0 := by simpa [lo,e₀] using m₂
  subst x₀
  have c : y^2+z^2 = 1 := by simp only [lo] at m₁; linear_combination -m₁
  obtain ⟨p,q,pq,h₁,h₂⟩ : ∃ p q : ℝ, p^2+q^2 = 1 ∧ p^2-q^2 = -z ∧ 2*p*q = y := by
    have z₁ : -1 ≤ z ∧ z ≤ 1 := abs_le.mp (by
      rw [←sq_le_one_iff_abs_le_one]; nlinarith only [c,sq_nonneg y])
    have a := Real.sq_sqrt (show 0 ≤ (1-z)/2 by linarith only [z₁.2])
    have b := Real.sq_sqrt (show 0 ≤ (1+z)/2 by linarith only [z₁.1])
    have k : (2*√((1-z)/2)*√((1+z)/2))^2 = y^2 := by
      rw [mul_pow,mul_pow,a,b]; linear_combination -c
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with t|t
    · exact ⟨_,_,by rw [a,b]; ring,by rw [a,b]; ring,t⟩
    · exact ⟨√((1-z)/2),-√((1+z)/2),by rw [neg_sq,a,b]; ring,by rw [neg_sq,a,b]; ring,
        by linear_combination -t⟩
  let G : Mat := fun u v => if u then (if v then p else q) else (if v then -q else p)
  have g : dt G = 1 := by
    simp only [G,dt,if_true,Bool.false_eq_true,if_false]; linear_combination pq
  refine ⟨Box.Spin.mul G F,by rw [dt_mul,g,d,one_mul],?_,?_⟩
  · rw [act_mul,ho]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [G,act,e₀,if_true,Bool.false_eq_true,if_false]
    · linear_combination pq
    · ring
    · ring
  · rw [act_mul,hm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [G,act,e₂,if_true,Bool.false_eq_true,if_false]
    · ring
    · linear_combination y*h₁+z*h₂
    · linear_combination z*h₁-y*h₂-c

/-- Two placements with the same images of point and normal agree up to sign. -/
theorem place_unique {o n : Sp} (h : Spot o n) {F G : Mat} (f : dt F = 1) (g : dt G = 1)
    (e : act F o = act G o) (k : act F n = act G n) : PS F G := by
  refine same_act f g fun v => ?_
  have x := Hex.expand h.unit h.point h.on v
  rw [x]
  have sub (A : Mat) (u v : Sp) : act A (u-v) = act A u-act A v := by
    rw [sub_eq_add_neg,act_add,show -v = (-1:ℝ) • v by module,act_smul]; module
  have w : act F (cr n o) = act G (cr n o) := by rw [←act_cr f,←act_cr g,e,k]
  simp only [act_add,sub,act_smul,e,k,w]

theorem act_diagonal (t : ℝ) (v : Sp) : act (diagonal t) v = roll e₂ t v := by
  have : diagonal t = mroll e₂ t := by
    have p : cosh (t/2)+sinh (t/2) = exp (t/2) := cosh_add_sinh _
    have m : cosh (t/2)-sinh (t/2) = exp (-(t/2)) := cosh_sub_sinh _
    have p' : (1:ℝ)/2*t = t/2 := by ring
    have m' : (-1:ℝ)/2*t = -(t/2) := by ring
    funext u v
    cases u <;> cases v <;>
      simp only [diagonal,mroll,e₂,Box.Tetra.orientation,if_true,Bool.false_eq_true,if_false,
        reduceCtorEq,p',m',←p,←m] <;> ring
  rw [this]; exact act_roll (by norm_num [e₂,lo]) t v

theorem dt_diagonal (t : ℝ) : dt (diagonal t) = 1 := by
  simp only [dt,diagonal,Box.Tetra.orientation]
  simp only [if_true,Bool.false_eq_true,if_false,reduceCtorEq,mul_zero,sub_zero]
  rw [←Real.exp_add,show (1:ℝ)/2*t+-1/2*t = 0 by ring,Real.exp_zero]

theorem dt_boost (s : ℝ) : dt (Development.boost s) = 1 := by
  simp only [dt,Development.boost,if_true,Bool.false_eq_true,if_false,reduceCtorEq]
  linear_combination cosh_sq_sub_sinh_sq (s/2)

theorem act_boost (s : ℝ) : act (Development.boost s) e₀ = cosh s • e₀-sinh s • e₂ ∧
    act (Development.boost s) e₂ = cosh s • e₂-sinh s • e₀ := by
  have c : cosh s = cosh (s/2)^2+sinh (s/2)^2 := by
    have := cosh_two_mul (s/2); rwa [show 2*(s/2) = s by ring] at this
  have t : sinh s = 2*sinh (s/2)*cosh (s/2) := by
    have := sinh_two_mul (s/2); rwa [show 2*(s/2) = s by ring] at this
  constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [act,Development.boost,e₀,e₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      if_true,Bool.false_eq_true,if_false,reduceCtorEq,c,t] <;> ring

theorem roll_self {n : Sp} (nn : lo n n = -1) (t : ℝ) : roll n t n = n := by
  have : cr n n = 0 := by ext <;> simp [cr] <;> ring
  rw [roll,this,nn]; module

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {c : Mark.L} {rank : ℕ → ℕ}

/-- The action seen from another frame. -/
def conjugate (M : Development.Action D) {F : Mat} (f : dt F = 1) : Development.Action D where
  R g := Box.Spin.mul F (Box.Spin.mul (M.R g) (inv2 F))
  one := by
    have h := (M.one.right (inv2 F)).left F
    rwa [mleft,inv2_right f] at h
  product g h := by
    have k := ((M.product g h).right (inv2 F)).left F
    have e : Box.Spin.mul F (Box.Spin.mul (Box.Spin.mul (M.R g) (M.R h)) (inv2 F)) =
        Box.Spin.mul (Box.Spin.mul F (Box.Spin.mul (M.R g) (inv2 F)))
          (Box.Spin.mul F (Box.Spin.mul (M.R h) (inv2 F))) := by
      simp only [assoc]
      rw [←assoc (inv2 F) F,inv2_left f,mleft]
    rwa [e] at k
  axis g := by
    obtain ⟨X,Y,p,q,h⟩ := M.axis g
    refine ⟨Box.Spin.mul X (inv2 F),Box.Spin.mul F Y,?_,?_,?_⟩
    · rw [assoc,←assoc Y,p,mleft,inv2_right f]
    · rw [assoc,←assoc (inv2 F),inv2_left f,mleft,q]
    · have e : Box.Spin.mul (Box.Spin.mul X (inv2 F)) (Box.Spin.mul F (Box.Spin.mul (M.R g) (inv2 F))) =
          Box.Spin.mul (Box.Spin.mul X (M.R g)) (inv2 F) := by
        simp only [assoc]
        rw [←assoc (inv2 F) F,inv2_left f,mleft]
      rw [e,←assoc]
      exact h.right _

theorem conjugate_step (M : Development.Action D) {F X A Y : Mat} (f : dt F = 1) {g : D.Γ}
    (h : PS (Box.Spin.mul X (M.R g)) (Box.Spin.mul A Y)) :
    PS (Box.Spin.mul (Box.Spin.mul X (inv2 F)) ((conjugate M f).R g))
      (Box.Spin.mul A (Box.Spin.mul Y (inv2 F))) := by
  have e : Box.Spin.mul (Box.Spin.mul X (inv2 F)) ((conjugate M f).R g) =
      Box.Spin.mul (Box.Spin.mul X (M.R g)) (inv2 F) := by
    simp only [conjugate,assoc]
    rw [←assoc (inv2 F) F,inv2_left f,mleft]
  rw [e,←assoc]
  exact h.right _

/-- One lap of a circuit, as points and normals in the covering plane.
The frame (o,n) is where the lap reaches the cuff, (o',n') where it leaves. -/
structure Walk (J : Frames a) (B : Connector D c rank) (x : Box.Point) (i : ℕ) where
  o : ℕ → Sp
  n : ℕ → Sp
  o' : ℕ → Sp
  n' : ℕ → Sp
  spot : ∀ k < count i, Spot (o k) (n k)
  spot' : ∀ k < count i, Spot (o' k) (n' k)
  seam : ℕ → ℝ
  pos : ∀ k < count i, 0 ≤ seam k
  along : ∀ k < count i, let g := B.arc (which i) (here c i k)
    (J.T g).L (o' k) = roll (n k) (stepTurn x i k) (o k) ∧ (J.T g).L (n' k) = n k
  over : ∀ k < count i, let g := B.seam (which i) (here c i k)
    (J.T g).L (o ((k+1)%count i)) = cosh (seam k) • o' k-sinh (seam k) • n' k ∧
    (J.T g).L (n ((k+1)%count i)) = cosh (seam k) • n' k-sinh (seam k) • o' k
  collar : ∀ k < count i, ∀ v,
    (J.T (B.collar (which i) (here c i k))).L v = roll (n k) (stretch x i k) v
  first : ℕ → D.Γ
  next : ℕ → D.Γ
  turn₁ : ∀ k < count i, ∀ v, (J.T (first k)).L v = roll (n' k) (2*u x i k) v
  turn₂ : ∀ k < count i, ∀ v, (J.T (next k)).L v =
    roll (cosh (seam k) • n' k-sinh (seam k) • o' k) (-2*u x i (k+1)) v
  third : ∀ k < count i, D.length (first k*next k) = 2*otherEnd x i k

theorem range_step {n : ℕ} {b r : Mark.L} {k : ℕ} (h : List.range n = b++k::r) :
    k < n ∧ (r = [] ∧ (k+1)%n = 0 ∨ ∃ r', r = (k+1)::r' ∧ (k+1)%n = k+1) := by
  have len := congrArg List.length h
  simp only [List.length_range,List.length_append,List.length_cons] at len
  have at_ (m : ℕ) (hm : m < n) : (b++k::r)[m]'(by rw [←h]; simpa using hm) = m := by
    simp only [←h,List.getElem_range]
  have kb : k = b.length := by
    have := at_ b.length (by omega)
    simpa using this
  refine ⟨by omega,?_⟩
  cases r with
  | nil =>
    left
    simp only [List.length_nil] at len
    exact ⟨rfl,by rw [show k+1 = n by omega]; exact Nat.mod_self n⟩
  | cons s r' =>
    right
    simp only [List.length_cons] at len
    have := at_ (b.length+1) (by omega)
    rw [List.getElem_append_right (by omega)] at this
    simp at this
    exact ⟨r',by rw [this,kb],Nat.mod_eq_of_lt (by omega)⟩

theorem Walk.panels {J : Frames a} {B : Connector D c rank} {x : Box.Point} {i : ℕ}
    (W : Walk J B x i) (many : 0 < count i) : Nonempty (Panels B x i) := by
  obtain ⟨M,hM⟩ := matrices J
  have ex (k : ℕ) : ∃ F : Mat, dt F = 1 ∧ (k < count i → act F (W.o k) = e₀ ∧ act F (W.n k) = e₂) := by
    by_cases h : k < count i
    · obtain ⟨F,d,p⟩ := place (W.spot k h); exact ⟨F,d,fun _ => p⟩
    · exact ⟨one2,dt_unit,fun k => absurd k h⟩
  have ex' (k : ℕ) : ∃ F : Mat, dt F = 1 ∧ (k < count i → act F (W.o' k) = e₀ ∧ act F (W.n' k) = e₂) := by
    by_cases h : k < count i
    · obtain ⟨F,d,p⟩ := place (W.spot' k h); exact ⟨F,d,fun _ => p⟩
    · exact ⟨one2,dt_unit,fun k => absurd k h⟩
  choose F f hF using ex
  choose G g hG using ex'
  have sub (A : Mat) (u v : Sp) : act A (u-v) = act A u-act A v := by
    rw [sub_eq_add_neg,act_add,show -v = (-1:ℝ) • v by module,act_smul]; module
  have ee : lo e₂ e₂ = -1 := by norm_num [e₂,lo]
  let inc : Mark.L → Mat := fun w => match w with
    | [] => one2
    | k::_ => Box.Spin.mul (F k) (inv2 (F 0))
  let out : ℕ → Mat := fun k => Box.Spin.mul (G k) (inv2 (F 0))
  have full : inc (itinerary i) = one2 := by
    unfold itinerary
    obtain ⟨m,hm⟩ : ∃ m, count i = m+1 := ⟨count i-1,by omega⟩
    rw [hm,List.range_succ_eq_map]
    exact inv2_right (f 0)
  have move₁ {k : ℕ} (h : k < count i) : PS
      (Box.Spin.mul (F k) (M.R (B.arc (which i) (here c i k))))
      (Box.Spin.mul (diagonal (stepTurn x i k)) (G k)) := by
    obtain ⟨p,q⟩ := W.along k h
    refine place_unique (W.spot' k h) (by rw [dt_mul,f,(hM _).1,one_mul])
      (by rw [dt_mul,g,dt_diagonal,one_mul]) ?_ ?_
    · rw [act_mul,act_mul,(hM _).2,p,act_rolls (f k),(hF k h).1,(hF k h).2,(hG k h).1,act_diagonal]
    · rw [act_mul,act_mul,(hM _).2,q,(hF k h).2,(hG k h).2,act_diagonal,roll_self ee]
  have move₂ {k : ℕ} (h : k < count i) : PS
      (Box.Spin.mul (G k) (M.R (B.seam (which i) (here c i k))))
      (Box.Spin.mul (Development.boost (W.seam k)) (F ((k+1)%count i))) := by
    obtain ⟨p,q⟩ := W.over k h
    have h' := Nat.mod_lt (k+1) many
    refine place_unique (W.spot _ h') (by rw [dt_mul,g,(hM _).1,one_mul])
      (by rw [dt_mul,f,dt_boost,one_mul]) ?_ ?_
    · rw [act_mul,act_mul,(hM _).2,p,sub,act_smul,act_smul,(hG k h).1,(hG k h).2,(hF _ h').1,
        (act_boost _).1]
    · rw [act_mul,act_mul,(hM _).2,q,sub,act_smul,act_smul,(hG k h).1,(hG k h).2,(hF _ h').2,
        (act_boost _).2]
  have turn {X : Mat} (hX : dt X = 1) {n : Sp} (hn : act X n = e₂) {γ : D.Γ} {t : ℝ}
      (h : ∀ v, (J.T γ).L v = roll n t v) :
      PS (Box.Spin.mul X (M.R γ)) (Box.Spin.mul (diagonal t) X) := by
    refine same_act (by rw [dt_mul,hX,(hM _).1,one_mul]) (by rw [dt_mul,hX,dt_diagonal,one_mul]) fun v => ?_
    rw [act_mul,act_mul,(hM _).2,h,act_rolls hX,hn,act_diagonal]
  refine ⟨{
    D := conjugate M (f 0), incoming := inc, outgoing := out, start := full, finish := rfl
    seam := W.seam, pos := W.pos
    boundary := fun k h => ⟨W.first k,W.next k,out k,Box.Spin.mul (F 0) (inv2 (G k)),?_,?_,?_,?_,?_⟩
    annulus := ?_, perpendicular := ?_, period := ?_ }⟩
  · change Box.Spin.mul (Box.Spin.mul (F 0) (inv2 (G k))) (Box.Spin.mul (G k) (inv2 (F 0))) = one2
    rw [assoc,←assoc (inv2 (G k)),inv2_left (g k),mleft,inv2_right (f 0)]
  · change Box.Spin.mul (Box.Spin.mul (G k) (inv2 (F 0))) (Box.Spin.mul (F 0) (inv2 (G k))) = one2
    rw [assoc,←assoc (inv2 (F 0)),inv2_left (f 0),mleft,inv2_right (g k)]
  · exact conjugate_step M (f 0) (turn (g k) (hG k h).2 (W.turn₁ k h))
  · refine conjugate_step M (f 0) ?_
    refine same_act (by rw [dt_mul,g,(hM _).1,one_mul]) (by
      simp only [dt_mul,g,dt_boost,dt_diagonal,one_mul]) fun v => ?_
    have cancel (w : Sp) : act (Development.boost (W.seam k)) (act (Development.boost (-W.seam k)) w) = w := by
      have e : Box.Spin.mul (Development.boost (W.seam k)) (Development.boost (-W.seam k)) = one2 := by
        have c := cosh_sq_sub_sinh_sq (W.seam k/2)
        funext u v
        cases u <;> cases v <;>
          simp only [Box.Spin.mul,Development.boost,one2,Klein.Pants.Weave.unit,neg_div,cosh_neg,sinh_neg,
            if_true,Bool.false_eq_true,if_false,reduceCtorEq] <;>
          first | ring1 | linear_combination c
      rw [←act_mul,e,act_unit]
    rw [act_mul,(hM _).2,W.turn₂ k h,act_rolls (g k),sub,act_smul,act_smul,(hG k h).1,(hG k h).2]
    simp only [act_mul]
    rw [act_diagonal,act_rolls (dt_boost _),cancel,(act_boost _).2]
  · exact W.third k h
  · intro b k r e
    obtain ⟨h,_⟩ := range_step e
    exact conjugate_step M (f 0) (move₁ h)
  · intro b k r e
    obtain ⟨h,z⟩ := range_step e
    have key := conjugate_step M (f 0) (move₂ h)
    have : inc r = Box.Spin.mul (F ((k+1)%count i)) (inv2 (F 0)) := by
      rcases z with ⟨rfl,z⟩|⟨r',rfl,z⟩
      · rw [z]; exact (inv2_right (f 0)).symm
      · rw [z]
    rw [this]; exact key
  · intro b k r e
    obtain ⟨h,_⟩ := range_step e
    exact conjugate_step M (f 0) (turn (f k) (hF k h).2 (W.collar k h))

#print axioms Walk.panels
end
end Klein.Pants.Weave.Paving.Joint
