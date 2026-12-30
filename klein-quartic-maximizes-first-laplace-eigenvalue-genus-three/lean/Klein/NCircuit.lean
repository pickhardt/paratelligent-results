import NCharts
import NGlue

/-! # The seven circuits of the glued surface
The arms are the lifted cuffs, the arcs cross them, and the seams are trivial.
The frames of all seven circuits follow from the four loop relations. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 56000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

/-- A point at a fixed height above a line. -/
theorem above {o n : Sp} (h : Spot o n) : ∃ v : Sky, lo n v.val = 1/2 := by
  let t := arsinh (1/2)
  have ts : sinh t = 1/2 := sinh_arsinh _
  have q : lo (cosh t • o-sinh t • n) (cosh t • o-sinh t • n) = 1 := by
    simp only [Hex.lo_sub,Hex.lo_sub',Hex.lo_smul,Hex.lo_smul',h.point,h.on,lo_comm o,h.unit]
    linear_combination cosh_sq_sub_sinh_sq t
  refine ⟨⟨cosh t • o-sinh t • n,q,time_pos ⟨o,h.point,h.up⟩ (by rw [q]; exact one_pos) ?_⟩,?_⟩
  · change 0 < lo o _
    rw [Hex.lo_sub',Hex.lo_smul',Hex.lo_smul',h.point,lo_comm o,h.on]
    have := cosh_pos t; linarith only [this]
  · change lo n (cosh t • o-sinh t • n) = _
    rw [Hex.lo_sub',Hex.lo_smul',Hex.lo_smul',h.on,h.unit,ts]; ring

def Axis.moved {i : ℕ} (A : Axis J 1 i) (b : D.Γ) : Axis J b i where
  N := (J.T b).L A.N
  unit := ((J.T b).inner _ _).trans A.unit
  on s := by
    have h := A.on s
    rw [move_one] at h
    exact ((J.T b).inner _ _).trans h
  slide s t := by
    have h := A.slide s t
    rw [move_one,move_one] at h
    change (J.T b).L (line a i (s+t)).val = roll _ t ((J.T b).L (line a i s).val)
    rw [h,motion_rolls]

variable (P : ∀ v, Pant J label v fun s => rank (cuffOf c v s))

/-- The labels fix the direction of every boundary loop. -/
theorem port_direction (L : Labels J c rank label) {p : ℕ} (hp : p ∈ c) {κ ρ : Port}
    (e : nameAt c κ = p) (d : κ.1 ≠ ρ.1) {s : ℤ} (hs : Mark.Sign s) (h : L.into p s = ρ.1) :
    signAt P κ = -s := by
  subst e
  have N := port_sign P κ ((L.A _).moved (liftAt P κ))
  obtain ⟨v,hv⟩ := above ((P κ.1).spot₀ κ.2)
  have hv : lo (normalAt P κ) v.val = 1/2 := hv
  have lab := (P κ.1).side κ.2 v (by change |lo (normalAt P κ) _| ≤ _; rw [hv]; norm_num [abs_of_pos])
    (by change 0 < lo (normalAt P κ) _; rw [hv]; norm_num)
  let w := move J (liftAt P κ)⁻¹ v
  have vw : v = move J (liftAt P κ) w := by simp only [w]; rw [←move_mul,mul_inv_cancel,move_one]
  have hw : lo (normalAt P κ) v.val = -(signAt P κ:ℝ)*lo (L.A (nameAt c κ)).N w.val := by
    rw [N,Hex.lo_smul]; congr 1
    rw [vw]; exact (J.T (liftAt P κ)).inner _ _
  rw [hv] at hw
  rw [vw,down_move] at lab
  have near := L.near _ hp w
  unfold Labels.into at h
  rcases (P κ.1).sign κ.2 with k|k
  · have k : signAt P κ = 1 := k
    rw [k] at hw ⊢
    have x : lo (L.A (nameAt c κ)).N w.val = -1/2 := by push_cast at hw; linarith only [hw]
    have y := (near (by rw [x]; norm_num [abs_of_neg])).2 (by rw [x]; norm_num)
    rcases hs with rfl|rfl
    · rw [if_pos rfl] at h; exact absurd (lab.symm.trans (y.trans h)) d
    · rfl
  · have k : signAt P κ = -1 := k
    rw [k] at hw ⊢
    have x : lo (L.A (nameAt c κ)).N w.val = 1/2 := by push_cast at hw; linarith only [hw]
    have y := (near (by rw [x]; norm_num [abs_of_pos])).1 (by rw [x]; norm_num)
    rcases hs with rfl|rfl
    · rfl
    · rw [if_neg (by decide)] at h; exact absurd (lab.symm.trans (y.trans h)) d

/-- The first or last foot of a port. -/
def foot (ρ : Port) (b : ℤ) : Sp := if b = 1 then lastAt P ρ else firstAt P ρ

theorem foot_spot (ρ : Port) (b : ℤ) : Spot (foot P ρ b) (normalAt P ρ) := by
  unfold foot; split
  · exact (P ρ.1).spot₁ ρ.2
  · exact (P ρ.1).spot₀ ρ.2

theorem foot_roll (ρ : Port) {b : ℤ} (hb : b = 0 ∨ b = 1) :
    foot P ρ b = roll (-normalAt P ρ) (b*(l (rank (nameAt c ρ))/2)) (firstAt P ρ) := by
  rcases hb with rfl|rfl
  · rw [foot,if_neg (by decide)]; simp [roll]
  · rw [foot,if_pos rfl]
    have t := (P ρ.1).turn ρ.2
    have r := roll_neg (normalAt P ρ) (-(l (rank (nameAt c ρ))/2)) (firstAt P ρ)
    rw [neg_neg] at r
    rw [Int.cast_one,one_mul,r]; exact t

/-- The deck elements of the circuits, read from the four pairs of pants. -/
def pantsTemplate {R : ℤ} (hR : Mark.Sign R) : Template D where
  reversal := R
  unit := hR
  arm j p := liftAt P (Rim.source c j p)
  arc j p := around P (Rim.source c j p)^Rim.correction c j p*
    (liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹)
  seam _ _ := 1

theorem coordinates_cuff (n : Primitive.Named g c q) (e : ℕ) :
    coordinates P n (Box.Tetra.cuff e) = l (rank (name c e))/2 := by
  have h : (Box.Tetra.cuff e).val < 6 := Nat.mod_lt _ (by decide)
  rw [coordinates,if_pos h]
  change l (rank (name c (e%6)))/2 = _
  simp only [name,Nat.mod_mod]

theorem coordinates_twist (n : Primitive.Named g c q) {e : ℕ} {i : Fin 6} (h : i.val = e) :
    coordinates P n (Box.Tetra.twist e) = measured P n i := by
  have v : (Box.Tetra.twist e).val = e%6+6 := rfl
  have h' : ¬ (Box.Tetra.twist e).val < 6 := by omega
  rw [coordinates,if_neg h']
  congr 1; ext
  change ((Box.Tetra.twist e).val-6)%6 = i.val
  have := i.isLt; omega

/-- Three loops around one pair of pants, starting anywhere. -/
theorem cyclic (v : Fin 4) (s : Fin 3) :
    around P (v,s+2)*around P (v,s+1)*around P (v,s) = 1 := by
  have h : around P (v,2)*around P (v,1)*around P (v,0) = 1 := (P v).relation
  have h' : around P (v,2) = (around P (v,1)*around P (v,0))⁻¹ := by
    rw [mul_assoc] at h; exact eq_inv_of_mul_eq_one_left h
  fin_cases s
  · exact h
  · change around P (v,0)*around P (v,2)*around P (v,1) = 1
    rw [h']; group
  · change around P (v,1)*around P (v,0)*around P (v,2) = 1
    rw [h']; group

theorem around_length (κ : Port) : D.length (around P κ) = l (rank (nameAt c κ)) :=
  loop_length J _ _ ((P κ.1).sign κ.2)

theorem conj_length (b : D.Γ) (κ : Port) : D.length (b*around P κ*b⁻¹) = l (rank (nameAt c κ)) := by
  have : b*around P κ*b⁻¹ = (b*liftAt P κ)*D.axis (rank (nameAt c κ))^signAt P κ*(b*liftAt P κ)⁻¹ := by
    unfold around; group
  rw [this]; exact loop_length J _ _ ((P κ.1).sign κ.2)

theorem circuit (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) (j : Fin 7) :
    Nonempty (Panels ((pantsTemplate P F.1).connector n m) (coordinates P n) (Strip.index j)) := by
  obtain ⟨wi,many,T⟩ := lap_table n j
  obtain ⟨L,hL,_⟩ := F.2
  set i := Strip.index j
  let B := (pantsTemplate P F.1).connector n m
  let src : ℕ → Port := fun k => Rim.source c j (here c i k)
  let snk : ℕ → Port := fun k => Rim.sink c j (here c i k)
  let ent : ℕ → ℤ := fun k => Rim.entry c j (here c i k)
  let dep : ℕ → ℤ := fun k => Rim.depart c j (here c i k)
  let next : ℕ → ℕ := fun k => (k+1)%count i
  have b4 : count i ≤ 4 := by unfold count; split <;> decide
  have T (k : ℕ) (hk : k < count i) := T ⟨k,by omega⟩ hk
  have hcuff (k : ℕ) : u (coordinates P n) i k = l (rank (here c i k))/2 := coordinates_cuff P n _
  have next_lt (k : ℕ) : next k < count i := Nat.mod_lt _ many
  have depU {k : ℕ} (hk : k < count i) : dep k = 0 ∨ dep k = 1 := by
    obtain ⟨_,_,_,_,_,_,_,h|h⟩ := T k hk
    · exact Or.inr h.2.1
    · exact Or.inl h.2.1
  let w : ℕ → ℝ := fun k => (P (snk k).1).w (if dep k = 1 then (snk k).2 else (snk k).2+2)
  have over {k : ℕ} (hk : k < count i) :
      foot P (src (next k)) (ent (next k)) =
        cosh (w k) • foot P (snk k) (dep k)-sinh (w k) • normalAt P (snk k) ∧
      -normalAt P (src (next k)) =
        cosh (w k) • normalAt P (snk k)-sinh (w k) • foot P (snk k) (dep k) := by
    obtain ⟨_,_,_,_,_,_,_,⟨h₁,h₂,h₃,_⟩|⟨h₁,h₂,h₃,_⟩⟩ := T k hk
    · have h₁ : src (next k) = ((snk k).1,(snk k).2+1) := h₁
      have h₂ : dep k = 1 := h₂
      have h₃ : ent (next k) = 0 := h₃
      simp only [w,foot,h₁,h₂,h₃,if_true,zero_ne_one,if_false]
      refine ⟨(P (snk k).1).step₁ _,?_⟩
      change -(P (snk k).1).ν ((snk k).2+1) = _
      rw [(P (snk k).1).step₂]; module
    · have h₁ : src (next k) = ((snk k).1,(snk k).2+2) := h₁
      have h₂ : dep k = 0 := h₂
      have h₃ : ent (next k) = 1 := h₃
      simp only [w,foot,h₁,h₂,h₃,if_true,zero_ne_one,if_false]
      have s₁ := (P (snk k).1).step₁ ((snk k).2+2)
      have s₂ := (P (snk k).1).step₂ ((snk k).2+2)
      rw [(three (snk k).2).2.1] at s₁ s₂
      change (P (snk k).1).f₁ ((snk k).2+2) = _ • (P (snk k).1).f₀ (snk k).2-_ • (P (snk k).1).ν (snk k).2 ∧
        -(P (snk k).1).ν ((snk k).2+2) = _ • (P (snk k).1).ν (snk k).2-_ • (P (snk k).1).f₀ (snk k).2
      rw [s₁,s₂]
      have cs := cosh_sq_sub_sinh_sq ((P (snk k).1).w ((snk k).2+2))
      constructor <;> match_scalars <;> first | ring1 | linear_combination cs | linear_combination -cs
  refine Walk.panels (J := J) (B := B) {
    o := fun k => foot P (src k) (ent k), n := fun k => -normalAt P (src k)
    o' := fun k => foot P (snk k) (dep k), n' := fun k => normalAt P (snk k)
    spot := fun k _ => neg_spot (foot_spot P _ _), spot' := fun k _ => foot_spot P _ _
    seam := w, pos := fun k _ => (P _).pos _
    along := ?_, over := ?_, collar := ?_
    first := fun k => (around P (snk k))⁻¹, next := fun k => (around P (src (next k)))⁻¹
    turn₁ := ?_, turn₂ := ?_, third := ?_ } many
  · intro k hk
    obtain ⟨mem,ed,s₁,s₂,ne,eb,_,_⟩ := T k hk
    have s₁ : nameAt c (src k) = here c i k := s₁
    have s₂ : nameAt c (snk k) = here c i k := s₂
    have eb : ent k = 0 ∨ ent k = 1 := eb
    have jn := join P (s₁.trans s₂.symm) ne
    have ld := joined P n j (here c i k)
    change (J.T (liftAt P (src k)*(liftAt P (snk k))⁻¹)).L (firstAt P (snk k)) =
      roll (-normalAt P (src k)) _ (firstAt P (src k)) at ld
    have nn : lo (-normalAt P (src k)) (-normalAt P (src k)) = -1 :=
      (neg_spot ((P (src k).1).spot₀ (src k).2)).unit
    have ae : B.arc (which i) (here c i k) = around P (src k)^Rim.correction c j (here c i k)*
        (liftAt P (src k)*(liftAt P (snk k))⁻¹) := by rw [wi]; rfl
    rw [ae]
    have pw (v : Sp) : (J.T (around P (src k)^Rim.correction c j (here c i k))).L v =
        roll (-normalAt P (src k)) (Rim.correction c j (here c i k)*l (rank (here c i k))) v := by
      rw [around_pow,s₁]
      have := roll_neg (normalAt P (src k)) (-(Rim.correction c j (here c i k)*l (rank (here c i k)))) v
      rw [neg_neg] at this; exact this.symm
    constructor
    · rw [J.mul]
      rw [pw,foot_roll P (snk k) (depU hk),motion_rolls,map_neg,jn,neg_neg,ld,foot_roll P (src k) eb,s₁,s₂]
      have r := roll_neg (normalAt P (src k)) (dep k*(l (rank (here c i k))/2))
      rw [←r,roll_add nn,roll_add nn,roll_add nn]
      congr 1
      have dis := Rim.displacement n j.isLt mem (l (rank (here c i k))/2)
        (measured P n (Rim.edgeNo c j (here c i k) 0)) (Rim.correction c j (here c i k))
      rw [Rim.fromRaw,sub_self,Int.cast_zero,zero_mul,add_zero] at dis
      have st : stepTurn (coordinates P n) i k = measured P n (Rim.edgeNo c j (here c i k) 0)+
          (Strip.base j:ℝ)*(l (rank (here c i k))/2) := by
        rw [stepTurn,halfTurn,coordinates_twist P n ed,coordinates_cuff,wi]; rfl
      rw [st]
      change _ = _+(Rim.entry c j (here c i k):ℝ)*_
      have dd : (dep k:ℝ) = (Rim.depart c j (here c i k):ℝ) := rfl
      rw [dd]
      linear_combination dis
    · rw [J.mul]
      rw [jn,pw,roll_self nn]
  · intro k hk
    obtain ⟨o₁,o₂⟩ := over hk
    exact ⟨(J.one _).trans o₁,(J.one _).trans o₂⟩
  · intro k hk v
    obtain ⟨mem,_,s₁,_,ne,_,_,_⟩ := T k hk
    have s₁ : nameAt c (src k) = here c i k := s₁
    have hc : here c i k ∈ c := ((turns n).2.2 j).2 _ mem
    have dr := port_direction P L hc s₁ ne
      (signedDir F.1 (Labels.unitProduct n m mem)) (hL j _ mem)
    have e : B.collar (which i) (here c i k) = around P (src k) := by
      rw [wi]
      change (liftAt P (src k)*D.axis (rank (here c i k))^(R*directions n m (here c i k))*
        (liftAt P (src k))⁻¹)^(-flow c j (here c i k)) = _
      rw [conj_zpow,←zpow_mul,around,s₁,dr]
      congr 3; ring
    rw [e]
    have p := around_pow P (src k) 1 v
    rw [zpow_one] at p
    rw [p,s₁]
    have := roll_neg (normalAt P (src k)) (-((1:ℤ)*l (rank (here c i k)))) v
    rw [←this]; congr 1; push_cast
    have cc := coordinates_cuff P n (Box.Tetra.edge i k)
    change _ = 2*coordinates P n (Box.Tetra.cuff (Box.Tetra.edge i k))
    rw [cc]; change _ = 2*(l (rank (here c i k))/2); ring
  · intro k hk v
    obtain ⟨_,_,_,s₂,_,_,_,_⟩ := T k hk
    have s₂ : nameAt c (snk k) = here c i k := s₂
    have p := around_pow P (snk k) (-1) v
    rw [zpow_neg_one] at p
    rw [p,s₂,hcuff]; congr 1; push_cast; ring
  · intro k hk v
    obtain ⟨_,_,s₁,_,_,_,_,_⟩ := T _ (next_lt k)
    have s₁ : nameAt c (src (next k)) = here c i (next k) := s₁
    obtain ⟨_,_,_,_,_,_,nm,_⟩ := T k hk
    have nm : here c i (k+1) = here c i (next k) := nm
    rw [←(over hk).2,hcuff,nm]
    have p := around_pow P (src (next k)) (-1) v
    rw [zpow_neg_one] at p
    have r := roll_neg (normalAt P (src (next k))) (2*(l (rank (here c i (next k)))/2)) v
    rw [p,s₁,show -2*(l (rank (here c i (next k)))/2) = -(2*(l (rank (here c i (next k)))/2)) by ring,r]
    congr 1; push_cast; ring
  · intro k hk
    have oe : 2*otherEnd (coordinates P n) i k =
        l (rank (name c (other (Box.Tetra.edge i k) (Box.Tetra.edge i (k+1))))) := by
      rw [otherEnd,coordinates_cuff]; ring
    rw [oe]
    have cy := cyclic P (snk k).1 (snk k).2
    obtain ⟨_,_,_,_,_,_,_,⟨h₁,_,_,h₄⟩|⟨h₁,_,_,h₄⟩⟩ := T k hk
    · have h₁ : src (next k) = ((snk k).1,(snk k).2+1) := h₁
      rw [h₄,h₁]
      have : (around P (snk k))⁻¹*(around P ((snk k).1,(snk k).2+1))⁻¹ =
          around P ((snk k).1,(snk k).2+2) := by
        rw [mul_assoc] at cy
        rw [eq_inv_of_mul_eq_one_left cy,mul_inv_rev]
      rw [this]; exact around_length P _
    · have h₁ : src (next k) = ((snk k).1,(snk k).2+2) := h₁
      rw [h₄,h₁]
      have : (around P (snk k))⁻¹*(around P ((snk k).1,(snk k).2+2))⁻¹ =
          (around P (snk k))⁻¹*around P ((snk k).1,(snk k).2+1)*(around P (snk k))⁻¹⁻¹ := by
        rw [mul_assoc] at cy
        rw [eq_inv_of_mul_eq_one_left cy]; group
      rw [this]; exact conj_length P _ _

/-- The loop relation of one pair of pants, with its cuffs in the reference order. -/
def PantsLoop (D : Weave.Deck C.surface) (c : Mark.L) (rank : ℕ → ℕ) (v : Fin 4) : Prop :=
  ∃ P K : D.Γ, ∃ L : Loop D c rank (cuffOf c v 0) (cuffOf c v 1) P K, L.third = cuffOf c v 2

theorem four_pants (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) (H : ∀ v, PantsLoop D c rank v)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) :
    ∀ v, Nonempty (Pant J label v fun s => rank (cuffOf c v s)) := by
  intro v
  obtain ⟨X,K,L,h⟩ := H v
  have sub := (layoutFacts m.layout).2.2.1
  exact L.pant F.2.choose n h sys (fun i hi => short _ (m.early i (sub hi)))
    (fun _ hi _ hj _ _ => cuffs_apart m hi hj)

/-- Any two sides of a glued pair of pants satisfy the loop relation. -/
theorem pant_loop (n : Primitive.Named g c q) (v : Fin 4) {s t : Fin 3} (st : s ≠ t) (z : ℤ) :
    Nonempty (Loop D c rank (cuffOf c v s) (cuffOf c v t)
      (liftAt P (v,s)*D.axis (rank (cuffOf c v s))^z) (liftAt P (v,t))) := by
  obtain ⟨mem,ne⟩ := sided n v
  have cy := cyclic P v
  have sg (s) := (P v).sign s
  have neg {e : ℤ} (h : Mark.Sign e) : Mark.Sign (-e) := by rcases h with rfl|rfl <;> simp [Mark.Sign]
  have shift (e : ℤ) : liftAt P (v,s)*D.axis (rank (cuffOf c v s))^z*D.axis (rank (cuffOf c v s))^e*
      (liftAt P (v,s)*D.axis (rank (cuffOf c v s))^z)⁻¹ =
      liftAt P (v,s)*D.axis (rank (cuffOf c v s))^e*(liftAt P (v,s))⁻¹ := by
    have : D.axis (rank (cuffOf c v s))^z*D.axis (rank (cuffOf c v s))^e =
        D.axis (rank (cuffOf c v s))^e*D.axis (rank (cuffOf c v s))^z := by
      rw [←zpow_add,←zpow_add,add_comm]
    rw [mul_assoc (liftAt P (v,s)),this]; group
  have inv (κ : Port) : liftAt P κ*D.axis (rank (nameAt c κ))^(-signAt P κ)*(liftAt P κ)⁻¹ =
      (around P κ)⁻¹ := by unfold around; group
  have cases_ : t = s+1 ∨ t = s+2 := by
    have all : ∀ s t : Fin 3, s ≠ t → t = s+1 ∨ t = s+2 := by decide
    exact all s t st
  have distinct : ∀ s : Fin 3, cuffOf c v (s+2) ≠ cuffOf c v s ∧ cuffOf c v (s+2) ≠ cuffOf c v (s+1) ∧
      cuffOf c v (s+1) ≠ cuffOf c v s := by
    intro s
    have h := ne (s+2)
    rw [(three s).2.1] at h
    have h' := ne (s+1)
    rw [(three s).2.2.1] at h'
    exact ⟨h,h'.symm,(ne s).symm⟩
  have key : around P (v,s+2) = (around P (v,s+1)*around P (v,s))⁻¹ := by
    have := cy s
    rw [mul_assoc] at this; exact eq_inv_of_mul_eq_one_left this
  obtain ⟨d₀,d₁,d₂⟩ := distinct s
  rcases cases_ with rfl|rfl
  · refine ⟨⟨cuffOf c v (s+2),(mem _).1,d₀,d₁,liftAt P (v,s+2),
      -signAt P (v,s),-signAt P (v,s+1),signAt P (v,s+2),neg (sg _),neg (sg _),sg _,?_⟩⟩
    rw [shift]
    have a₁ := inv (v,s)
    have a₂ := inv (v,s+1)
    change liftAt P (v,s)*D.axis (rank (cuffOf c v s))^(-signAt P (v,s))*(liftAt P (v,s))⁻¹ = _ at a₁
    change liftAt P (v,s+1)*D.axis (rank (cuffOf c v (s+1)))^(-signAt P (v,s+1))*(liftAt P (v,s+1))⁻¹ = _ at a₂
    rw [a₁,a₂,←mul_inv_rev,←key]; rfl
  · refine ⟨⟨cuffOf c v (s+1),(mem _).1,d₂,d₁.symm,liftAt P (v,s+1),
      signAt P (v,s),signAt P (v,s+2),-signAt P (v,s+1),sg _,sg _,neg (sg _),?_⟩⟩
    rw [shift]
    have a := inv (v,s+1)
    change liftAt P (v,s+1)*D.axis (rank (cuffOf c v (s+1)))^(-signAt P (v,s+1))*(liftAt P (v,s+1))⁻¹ = _ at a
    rw [a]
    change around P (v,s)*around P (v,s+2) = _
    rw [key]; group

#print axioms circuit
#print axioms four_pants
#print axioms pant_loop
end
end Klein.Pants.Weave.Paving.Joint
