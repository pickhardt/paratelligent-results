import NPant

/-! # Gluing the four pairs of pants
Crossing a cuff turns the normal around. The place where the reference foot
of one side lands on the other side is the twist. With these six numbers,
every lap of the seven circuits has the prescribed turns. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 56000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

theorem roll_add {n : Sp} (nn : lo n n = -1) (s t : ℝ) (v : Sp) :
    roll n s (roll n t v) = roll n (s+t) v := by
  rw [←act_roll nn,←act_roll nn,←act_roll nn,←act_mul]
  congr 1
  have h : (s+t)/2 = s/2+t/2 := by ring
  have nn' : n.1*n.1-(n.2.1*n.2.1+n.2.2*n.2.2) = -1 := nn
  funext u v
  cases u <;> cases v <;>
    simp only [Box.Spin.mul,mroll,if_true,Bool.false_eq_true,if_false,h,cosh_add,sinh_add] <;>
    first | ring1 | linear_combination -(sinh (s/2)*sinh (t/2))*nn'

theorem motion_rolls (J : Frames a) (g : D.Γ) (n v : Sp) (t : ℝ) :
    (J.T g).L (roll n t v) = roll ((J.T g).L n) t ((J.T g).L v) := by
  obtain ⟨M,h⟩ := matrices J
  simp only [←(h g).2]
  exact act_rolls (h g).1 n v t

/-- Two points of one line differ by a translation along it. -/
theorem between {o o' n : Sp} (h : Spot o n) (h' : Spot o' n) : ∃ t, o' = roll n t o := by
  have ex := Hex.expand h.unit h.point h.on o'
  rw [lo_comm o' n,h'.on] at ex
  set A := lo o' o
  set B := lo o' (cr n o)
  have cc := cr_unit h.unit h.point h.on
  have oc : lo o (cr n o) = 0 := cr_right _ _
  have sq : A^2 = B^2+1 := by
    have := h'.point
    rw [ex] at this
    simp only [Hex.lo_sub,Hex.lo_sub',Hex.lo_smul,Hex.lo_smul',h.point,cc,oc,lo_comm (cr n o) o,
      h.on,lo_comm o n,cr_self,lo_comm (cr n o) n,h.unit] at this
    linear_combination this
  have A₀ : 0 < A := upper_pos h'.point h.point h'.up h.up
  have s : sinh (arsinh (-B)) = -B := sinh_arsinh _
  have k : cosh (arsinh (-B)) = A := by
    have := cosh_sq (arsinh (-B))
    rw [s] at this
    exact (sq_eq_sq₀ (cosh_pos _).le A₀.le).mp (by linear_combination this-sq)
  refine ⟨arsinh (-B),?_⟩
  rw [roll,s,k,lo_comm o n,h.on]
  conv_lhs => rw [ex]
  module

theorem roll_spot {o n : Sp} (h : Spot o n) (t : ℝ) (up : 0 < (roll n t o).1) : Spot (roll n t o) n := by
  have on := h.on
  have no : lo o n = 0 := by rw [lo_comm]; exact on
  have e : roll n t o = cosh t • o+sinh t • cr n o := by rw [roll,no]; module
  refine ⟨?_,up,h.unit,?_⟩
  · rw [e]
    simp only [Hex.lo_add,Hex.lo_add',Hex.lo_smul,Hex.lo_smul',h.point,cr_unit h.unit h.point on,
      cr_right,lo_comm (cr n o) o]
    linear_combination cosh_sq_sub_sinh_sq t
  · rw [e]; simp only [Hex.lo_add',Hex.lo_smul',on,cr_self]; ring

variable (P : ∀ v, Pant J label v fun s => rank (cuffOf c v s))

abbrev liftAt (κ : Port) := (P κ.1).G κ.2
abbrev signAt (κ : Port) := (P κ.1).δ κ.2
abbrev normalAt (κ : Port) := (P κ.1).ν κ.2
abbrev firstAt (κ : Port) := (P κ.1).f₀ κ.2
abbrev lastAt (κ : Port) := (P κ.1).f₁ κ.2
abbrev nameAt (c : Mark.L) (κ : Port) := cuffOf c κ.1 κ.2
/-- The boundary loop at a port. -/
def around (κ : Port) : D.Γ := liftAt P κ*D.axis (rank (nameAt c κ))^signAt P κ*(liftAt P κ)⁻¹

/-- The normal, the axis and the sign of a port fit together. -/
theorem port_sign (κ : Port) (A : Axis J (liftAt P κ) (rank (nameAt c κ))) :
    normalAt P κ = (-(signAt P κ:ℝ)) • A.N := by
  obtain ⟨e,ee,h⟩ := A.same ((P κ.1).spot₀ κ.2).unit ((P κ.1).on κ.2)
  have h : normalAt P κ = e • A.N := h
  let o := (move J (liftAt P κ) (line a (rank (nameAt c κ)) 0)).val
  have on : lo o A.N = 0 := by rw [lo_comm]; exact A.on 0
  have k := (A.deck (signAt P κ) o).symm.trans ((P κ.1).loop κ.2 o)
  change _ = roll (normalAt P κ) _ _ at k
  rw [h,roll_sign ee] at k
  have t := congrArg (lo (cr A.N o)) k
  have cc : lo (cr A.N o) (cr A.N o) = -1 := cr_unit A.unit (unit_sky _) (A.on 0)
  have co : lo (cr A.N o) o = 0 := by rw [lo_comm]; exact cr_right _ _
  simp only [roll,on,Hex.lo_add',Hex.lo_smul',co,cc,mul_zero,zero_mul,zero_add,add_zero] at t
  have t' : sinh (signAt P κ*l (rank (nameAt c κ))) = sinh (e*(-l (rank (nameAt c κ)))) := by
    linear_combination -t
  have z := sinh_injective t'
  have : (signAt P κ:ℝ) = -e := mul_right_cancel₀ (C.positiveLength (rank (nameAt c κ))).ne'
    (by linear_combination z)
  rw [this,neg_neg]; exact h

theorem around_pow (κ : Port) (z : ℤ) (v : Sp) :
    (J.T (around P κ^z)).L v = roll (normalAt P κ) (-(z*l (rank (nameAt c κ)))) v := by
  obtain ⟨A⟩ := axis J (liftAt P κ) (rank (nameAt c κ))
  have ss := sign_cast ((P κ.1).sign κ.2)
  have e : around P κ^z = liftAt P κ*D.axis (rank (nameAt c κ))^(signAt P κ*z)*(liftAt P κ)⁻¹ := by
    rw [around,conj_zpow,zpow_mul]
  rw [e,A.deck,port_sign P κ A,roll_sign (by linear_combination ss)]
  congr 1; push_cast; ring

/-- Crossing a cuff reverses its inward normal. -/
theorem join {κ ρ : Port} (e : nameAt c κ = nameAt c ρ) (d : κ.1 ≠ ρ.1) :
    (J.T (liftAt P κ*(liftAt P ρ)⁻¹)).L (normalAt P ρ) = -normalAt P κ := by
  set T := liftAt P κ*(liftAt P ρ)⁻¹
  have line_ (t : ℝ) : move J T (move J (liftAt P ρ) (line a (rank (nameAt c ρ)) t)) =
      move J (liftAt P κ) (line a (rank (nameAt c κ)) t) := by
    rw [←move_mul,e]; congr 1; simp [T]
  obtain ⟨A⟩ := axis J (liftAt P κ) (rank (nameAt c κ))
  obtain ⟨f,ff,hf⟩ := A.same (M := (J.T T).L (normalAt P ρ))
    (((J.T T).inner _ _).trans ((P ρ.1).spot₀ ρ.2).unit) (fun s => by
      rw [←line_]; exact ((J.T T).inner _ _).trans ((P ρ.1).on ρ.2 s))
  have s := port_sign P κ A
  have ss := sign_cast ((P κ.1).sign κ.2)
  have rel : (J.T T).L (normalAt P ρ) = (-(f*signAt P κ)) • normalAt P κ := by
    rw [hf,s,smul_smul]; congr 1; linear_combination -f*ss
  have sq : (-(f*signAt P κ:ℝ))*(-(f*signAt P κ)) = 1 := by linear_combination ff*(signAt P κ*signAt P κ:ℝ)+ss
  rcases mul_self_eq_one_iff.mp sq with h|h
  · exfalso
    rw [h,one_smul] at rel
    let o := move J (liftAt P ρ) (line a (rank (nameAt c ρ)) 0)
    have nn := ((P ρ.1).spot₀ ρ.2).unit
    have on : lo (normalAt P ρ) o.val = 0 := (P ρ.1).on ρ.2 0
    let t := arsinh (1/2)
    have ts : sinh t = 1/2 := sinh_arsinh _
    let v : Sky := ⟨cosh t • o.val-sinh t • normalAt P ρ,by
      have q : lo (cosh t • o.val-sinh t • normalAt P ρ) (cosh t • o.val-sinh t • normalAt P ρ) = 1 := by
        simp only [Hex.lo_sub,Hex.lo_sub',Hex.lo_smul,Hex.lo_smul',unit_sky o,on,lo_comm o.val,nn]
        linear_combination cosh_sq_sub_sinh_sq t
      refine ⟨q,time_pos o (by rw [q]; exact one_pos) ?_⟩
      rw [Hex.lo_sub',Hex.lo_smul',Hex.lo_smul',unit_sky o,lo_comm o.val,on]
      have := cosh_pos t; linarith only [this]⟩
    have hv : lo (normalAt P ρ) v.val = 1/2 := by
      simp only [v,Hex.lo_sub',Hex.lo_smul',on,nn,ts]; ring
    have hv' : lo (normalAt P κ) (move J T v).val = 1/2 := by
      rw [←rel]; exact ((J.T T).inner _ _).trans hv
    have a₁ := (P ρ.1).side ρ.2 v (by change |lo (normalAt P ρ) _| ≤ _; rw [hv]; norm_num [abs_of_pos])
      (by change 0 < lo (normalAt P ρ) _; rw [hv]; norm_num)
    have a₂ := (P κ.1).side κ.2 (move J T v)
      (by change |lo (normalAt P κ) _| ≤ _; rw [hv']; norm_num [abs_of_pos])
      (by change 0 < lo (normalAt P κ) _; rw [hv']; norm_num)
    rw [down_move,a₁] at a₂
    exact d a₂.symm
  · rw [rel,h]; module

theorem neg_spot {o n : Sp} (h : Spot o n) : Spot o (-n) :=
  ⟨h.point,h.up,by rw [Hex.lo_neg,Hex.lo_neg',neg_neg]; exact h.unit,by rw [Hex.lo_neg,h.on,neg_zero]⟩

/-- The twist: where the reference foot of ρ lands on the side κ. -/
theorem lands {κ ρ : Port} (e : nameAt c κ = nameAt c ρ) (d : κ.1 ≠ ρ.1) :
    ∃ u, (J.T (liftAt P κ*(liftAt P ρ)⁻¹)).L (firstAt P ρ) =
      roll (-normalAt P κ) u (firstAt P κ) := by
  set T := liftAt P κ*(liftAt P ρ)⁻¹
  have s := (P ρ.1).spot₀ ρ.2
  refine between (neg_spot ((P κ.1).spot₀ κ.2)) ⟨((J.T T).inner _ _).trans s.point,
    (move J T ⟨firstAt P ρ,s.point,s.up⟩).property.2,(neg_spot ((P κ.1).spot₀ κ.2)).unit,?_⟩
  change lo (-normalAt P κ) _ = 0
  rw [←join P e d]; exact ((J.T T).inner _ _).trans s.on

/-- The same twist is read from either side. -/
theorem lands_back {κ ρ : Port} (e : nameAt c κ = nameAt c ρ) (d : κ.1 ≠ ρ.1) {u : ℝ}
    (h : (J.T (liftAt P κ*(liftAt P ρ)⁻¹)).L (firstAt P ρ) =
      roll (-normalAt P κ) u (firstAt P κ)) :
    (J.T (liftAt P ρ*(liftAt P κ)⁻¹)).L (firstAt P κ) = roll (-normalAt P ρ) u (firstAt P ρ) := by
  have k := join P e.symm d.symm
  set T := liftAt P κ*(liftAt P ρ)⁻¹
  have inv : (liftAt P ρ*(liftAt P κ)⁻¹)*T = 1 := by simp only [T]; group
  have b := congrArg (J.T (liftAt P ρ*(liftAt P κ)⁻¹)).L h
  rw [←J.mul,inv,J.one,motion_rolls,map_neg,k,neg_neg] at b
  have nn := ((P ρ.1).spot₀ ρ.2).unit
  have r : roll (-normalAt P ρ) u (firstAt P ρ) = roll (normalAt P ρ) (-u) (firstAt P ρ) := by
    have := roll_neg (normalAt P ρ) (-u) (firstAt P ρ)
    rwa [neg_neg] at this
  rw [r]
  conv_rhs => rw [b]
  rw [roll_add nn,neg_add_cancel,roll]; simp

theorem opposite_ports (n : Primitive.Named g c q) : ∀ e : Fin 6,
    nameAt c (origin e) = nameAt c (target e) ∧ (origin e).1 ≠ (target e).1 := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- The six measured twists. -/
def measured (n : Primitive.Named g c q) (e : Fin 6) : ℝ :=
  Classical.choose (lands P (opposite_ports n e).1 (opposite_ports n e).2)

/-- Half-lengths and twists read from the surface. -/
def coordinates (n : Primitive.Named g c q) : Box.Point := fun i =>
  if i.val < 6 then l (rank (name c i.val))/2 else measured P n ⟨(i.val-6)%6,by omega⟩

/-- Everything finite that a circuit needs. -/
def Laps (c : Mark.L) : Prop := ∀ j : Fin 7, which (Strip.index j) = j ∧ 0 < count (Strip.index j) ∧
  ∀ k : Fin 4, k.val < count (Strip.index j) →
    let i := Strip.index j
    let p := here c i k
    let r := here c i ((k+1)%count i)
    let κ := Rim.source c j p
    let ρ := Rim.sink c j p
    p ∈ slots c j ∧ (Rim.edgeNo c j p 0).val = Box.Tetra.edge i k ∧
    nameAt c κ = p ∧ nameAt c ρ = p ∧ κ.1 ≠ ρ.1 ∧
    (Rim.entry c j p = 0 ∨ Rim.entry c j p = 1) ∧
    name c (Box.Tetra.edge i (k+1)) = r ∧
    ((Rim.source c j r = (ρ.1,ρ.2+1) ∧ Rim.depart c j p = 1 ∧ Rim.entry c j r = 0 ∧
      name c (other (Box.Tetra.edge i k) (Box.Tetra.edge i (k+1))) = nameAt c (ρ.1,ρ.2+2)) ∨
     (Rim.source c j r = (ρ.1,ρ.2+2) ∧ Rim.depart c j p = 0 ∧ Rim.entry c j r = 1 ∧
      name c (other (Box.Tetra.edge i k) (Box.Tetra.edge i (k+1))) = nameAt c (ρ.1,ρ.2+1)))
instance (c : Mark.L) : Decidable (Laps c) := by unfold Laps; infer_instance
theorem lap_table (n : Primitive.Named g c q) : Laps c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem joined (n : Primitive.Named g c q) (j p : ℕ) :
    (J.T (liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹)).L (firstAt P (Rim.sink c j p)) =
      roll (-normalAt P (Rim.source c j p)) (measured P n (Rim.edgeNo c j p 0))
        (firstAt P (Rim.source c j p)) := by
  have o := opposite_ports n (Rim.edgeNo c j p 0)
  have h := Classical.choose_spec (lands P o.1 o.2)
  unfold Rim.source Rim.sink
  split
  · exact h
  · exact lands_back P o.1 o.2 h

/-- The length of a conjugate of a primitive loop. -/
theorem loop_length (J : Frames a) (b : D.Γ) (i : ℕ) {e : ℤ} (s : Mark.Sign e) :
    D.length (b*D.axis i^e*b⁻¹) = l i := by
  set γ := b*D.axis i^e*b⁻¹
  obtain ⟨A⟩ := axis J b i
  obtain ⟨n,nn,h⟩ := motion_roll J γ
  have t : tr (roll n (2*(D.length γ/2))) = tr (roll A.N (2*(e*l i/2))) := by
    congr 1; funext v
    rw [show 2*(D.length γ/2) = D.length γ by ring,show 2*(e*l i/2) = e*l i by ring,←h,←A.deck]
  rw [tr_roll _ _ nn,tr_roll _ _ A.unit] at t
  have c : cosh (D.length γ/2) = cosh (e*l i/2) :=
    (sq_eq_sq₀ (cosh_pos _).le (cosh_pos _).le).mp (by linear_combination t/4)
  have L := C.positiveLength i
  have p : 0 ≤ D.length γ := by
    rw [D.period]; exact mul_nonneg (Nat.cast_nonneg _) (C.positiveLength _).le
  have k : cosh (e*l i/2) = cosh (l i/2) := by
    rcases s with rfl|rfl
    · simp
    · rw [show ((-1:ℤ):ℝ)*l i/2 = -(l i/2) by push_cast; ring,cosh_neg]
  have u : |D.length γ/2| = |l i/2| := le_antisymm (cosh_le_cosh.mp (c.trans k).le)
    (cosh_le_cosh.mp (c.trans k).ge)
  rw [abs_of_nonneg (by positivity),abs_of_pos (by positivity)] at u
  linarith only [u]

#print axioms joined
end
end Klein.Pants.Weave.Paving.Joint
