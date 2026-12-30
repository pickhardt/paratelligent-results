import NApart

/-! # The hexagon from the group of a pair of pants
The only input about a pair of pants is the relation between its three
boundary loops. The seams, their feet, the side lengths, the rotations
and the absence of other cuffs inside the hexagon are conclusions. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {J : Frames a}

theorem move_one (v : Sky) : move J 1 v = v := Subtype.ext (J.one _)

theorem gram (g : D.Γ) (i : ℕ) (s t : ℝ) :
    lo (move J g (line a i s)).val (move J g (line a i t)).val = cosh (t-s) := by
  obtain ⟨x,w,tr,go⟩ := track J g i 0 (e := 1) (Or.inl rfl)
  have go' (u : ℝ) : (move J g (line a i u)).val = Hex.go x w u := by rw [go]; simp
  rw [go',go',tr.gram]

/-- Two lifts of one short closed geodesic that meet are the same line. -/
theorem one_curve (sys : ∀ i, 3.92932 < l i) {i : ℕ} (short : l i < 4.19) {g h : D.Γ} {s t : ℝ}
    (e : move J g (line a i s) = move J h (line a i t)) :
    ∀ u, ∃ v, move J g (line a i u) = move J h (line a i v) := by
  obtain ⟨m,m₀,m₁⟩ := lap (l i) (s-t) (C.positiveLength i)
  have pe : line a i (t+m*l i) = move J (D.axis i^m) (line a i t) := (axis_shift J i m t).symm
  have same : line a i (t+m*l i) = line a i s := by
    by_contra ne
    have d : down a (line a i (t+m*l i)) = down a (line a i s) := by
      rw [pe,down_move,←down_move J h,←e,down_move]
    obtain ⟨j,n,n1,le⟩ := C.toCover.motion (line a i (t+m*l i)).property (line a i s).property d
      (fun z => ne (Subtype.ext z))
    have q := gram (J := J) 1 i (t+m*l i) s
    rw [move_one,move_one] at q
    change _ ≤ lo _ _ at le
    rw [q,cosh_le_cosh] at le
    have big : 3.92932 < n*l j :=
      (sys j).trans_le (le_mul_of_one_le_left (C.positiveLength j).le (by exact_mod_cast n1))
    rw [abs_of_pos ((by norm_num : (0:ℝ) < 3.92932).trans big)] at le
    have : |s-(t+m*l i)| ≤ l i/2 := abs_le.mpr ⟨by linarith only [m₀],by linarith only [m₁]⟩
    linarith only [le,big,this,short]
  have gh : g = h*(D.axis i^m)⁻¹ := by
    apply deck_free J (line a i s)
    change move J g _ = move J _ _
    rw [e,move_mul,←same,pe,←move_mul J (D.axis i^m)⁻¹,inv_mul_cancel,move_one]
  intro u
  refine ⟨u+((-m:ℤ):ℝ)*l i,?_⟩
  rw [gh,move_mul,←zpow_neg,axis_shift]

/-- Two unit normals of one line agree up to sign. -/
theorem Axis.same {g : D.Γ} {i : ℕ} (A : Axis J g i) {M : Sp} (mm : lo M M = -1)
    (on : ∀ s, lo M (move J g (line a i s)).val = 0) : ∃ e : ℝ, e*e = 1 ∧ M = e • A.N := by
  let o := move J g (line a i 0)
  have oo := unit_sky o
  have no : lo A.N o.val = 0 := A.on 0
  have on' : lo o.val A.N = 0 := by rw [lo_comm]; exact no
  have m0 : lo M o.val = 0 := on 0
  have m1 : lo M (cr A.N o.val) = 0 := by
    have h := on (0+1)
    rw [A.slide] at h
    change lo M (roll A.N 1 o.val) = 0 at h
    simp only [roll,on',lo_add',lo_smul',m0] at h
    have := (sinh_pos_iff.mpr one_pos).ne'
    simpa [this] using h
  have ex := Hex.expand A.unit oo no M
  rw [m0,m1] at ex
  have ev : M = (-lo M A.N) • A.N := by
    conv_lhs => rw [ex]
    module
  refine ⟨-lo M A.N,?_,ev⟩
  have := mm
  rw [ev] at this
  simp only [lo_smul,lo_smul',A.unit] at this
  linear_combination -this

/-- Disjoint lifts of short curves are separated. -/
theorem spread (sys : ∀ i, 3.92932 < l i) {i k : ℕ} (hi : l i < 4.19) (hk : l k < 4.19)
    {g h : D.Γ} (A : Axis J g i) (B : Axis J h k)
    (no : ∀ s t, move J g (line a i s) ≠ move J h (line a k t)) : 1.22 ≤ |lo A.N B.N| := by
  have apart : 1 ≤ |lo A.N B.N| := by
    by_contra lt
    obtain ⟨v,vv,v0,x,y⟩ := meet A.unit B.unit (not_le.mp lt)
    obtain ⟨s,hs⟩ := (A.wall ⟨v,vv,v0⟩).mp x
    obtain ⟨t,ht⟩ := (B.wall ⟨v,vv,v0⟩).mp y
    exact no s t (hs.symm.trans ht)
  obtain ⟨e,sg,ee,pos⟩ : ∃ e : ℤ, Mark.Sign e ∧ (e:ℝ)*e = 1 ∧ |lo A.N B.N| = e*lo A.N B.N := by
    rcases abs_cases (lo A.N B.N) with ⟨r,_⟩|⟨r,_⟩
    · exact ⟨1,Or.inl rfl,by norm_num,by rw [r]; simp⟩
    · exact ⟨-1,Or.inr rfl,by norm_num,by rw [r]; simp⟩
  let γ := (g*D.axis i^(1:ℤ)*g⁻¹)*(h*D.axis k^e*h⁻¹)
  obtain ⟨b,hb⟩ := D.power γ
  obtain ⟨F⟩ := axis J b (D.root γ)
  set n := D.laps γ
  have prod (v : Sp) : roll A.N (2*(l i/2)) (roll (e • B.N : Sp) (2*(l k/2)) v) =
      roll F.N (2*(n*l (D.root γ)/2)) v := by
    have ez : ((e:ℤ) • B.N : Sp) = (e:ℝ) • B.N := by
      ext <;> simp
    have := J.mul (g*D.axis i^(1:ℤ)*g⁻¹) (h*D.axis k^e*h⁻¹) v
    change (J.T γ).L v = _ at this
    rw [hb,F.deck,B.deck] at this
    have q := A.deck 1 (roll B.N (e*l k) v)
    rw [q] at this
    rw [ez,roll_sign ee,mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,
      mul_div_cancel₀ _ two_ne_zero,this,Int.cast_one,one_mul]
  have ez : ((e:ℤ) • B.N : Sp) = (e:ℝ) • B.N := by ext <;> simp
  rw [ez] at prod
  have bb : lo ((e:ℝ) • B.N) ((e:ℝ) • B.N) = -1 := by
    rw [lo_smul,lo_smul',B.unit]; linear_combination -ee
  have trace := tr_two A.N ((e:ℝ) • B.N) (l i/2) (l k/2) A.unit bb
  rw [show (fun v => roll A.N (2*(l i/2)) (roll ((e:ℝ) • B.N) (2*(l k/2)) v)) =
    roll F.N (2*(n*l (D.root γ)/2)) from funext prod,tr_roll _ _ F.unit,lo_smul',←pos] at trace
  have hx := half_bounds (sys i) hi
  have hy := half_bounds (sys k) hk
  have si := sinh_pos_iff.mpr (half_pos (C.positiveLength i))
  have sk := sinh_pos_iff.mpr (half_pos (C.positiveLength k))
  have big : 3.62 ≤ cosh (n*l (D.root γ)/2) := by
    have n0 : n ≠ 0 := by
      intro z
      have fix : roll A.N (2*(l i/2)) ((e:ℝ) • B.N) = (e:ℝ) • B.N := by
        have := prod ((e:ℝ) • B.N)
        rw [z] at this
        have self (t : ℝ) (m : Sp) (mm : lo m m = -1) : roll m t m = m := by
          have : cr m m = 0 := by ext <;> simp [cr] <;> ring
          simp only [roll,this,mm]; module
        rw [self _ _ bb] at this
        rw [this]
        simp [roll]
      have one : 1 < cosh (2*(l i/2)) := by
        rw [cosh_two_mul,sinh_sq]; nlinarith only [hx.1]
      have key : ∀ s, lo A.N (move J h (line a k s)).val = 0 := by
        intro s
        have o := B.on s
        rcases fixed A.unit bb one fix with q|q
        · rw [←q,lo_smul,o,mul_zero]
        · have : A.N = -((e:ℝ) • B.N) := by rw [q]; module
          rw [this,lo_neg,lo_smul,o]; ring
      obtain ⟨s,hs⟩ := (A.wall _).mp (key 0)
      exact no s 0 hs.symm
    have pr := C.positiveLength (D.root γ)
    have low : 3.92932 < |(n:ℝ)*l (D.root γ)| := by
      rw [abs_mul,abs_of_pos pr]
      have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs n0
      exact (sys _).trans_le (le_mul_of_one_le_left pr.le this)
    rcases lt_or_ge |(n:ℝ)*l (D.root γ)| 4 with q|q
    · have := (half_bounds low (by linarith only [q])).1
      rwa [←cosh_abs,abs_div,abs_two]
    · have := (half_bounds (L := 4) (by norm_num) (by norm_num)).1
      refine this.trans ?_
      rw [cosh_le_cosh,abs_div,abs_div,abs_two,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith only [q]
  exact select_low apart si sk (cosh_sq _) (cosh_sq _) hx.1 hx.2 hy.1 hy.2 big
    (by linear_combination -trace/4)

#print axioms spread

/-- The relation of a pair of pants, seen from the lifts P and K. -/
structure Loop (D : Weave.Deck C.surface) (c : Mark.L) (rank : ℕ → ℕ) (p k : ℕ) (P K : D.Γ) where
  third : ℕ
  mem : third ∈ c
  other : third ≠ p
  diff : third ≠ k
  Q : D.Γ
  α : ℤ
  β : ℤ
  γ : ℤ
  sα : Mark.Sign α
  sβ : Mark.Sign β
  sγ : Mark.Sign γ
  relation : (P*D.axis (rank p)^α*P⁻¹)*(K*D.axis (rank k)^β*K⁻¹) =
    Q*D.axis (rank third)^γ*Q⁻¹
end
end Klein.Pants.Weave.Paving.Joint
