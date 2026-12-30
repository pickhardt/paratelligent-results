import NAssembly

/-! # The reflection as an automorphism
The covering group is described by the four pairs of pants. The reflection in
the seam between the first two sides of each pair of pants, with the twist
undone, is given by explicit words. It is an automorphism, reverses the cuffs
and turns every circuit into its mirror image. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Primitive Primitive.Lifted Strip Hexagonal Hex Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 56000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}
variable (P : ∀ v, Pant J label v fun s => rank (cuffOf c v s))

/-- The motion that crosses the cuff e. -/
def bridge (e : Fin 6) : D.Γ := liftAt P (origin e)*(liftAt P (target e))⁻¹

/-- A homomorphism with prescribed values on the pairs of pants and on the
crossings, up to a change of base point k in each pair of pants. -/
def Carries (β : Port → D.Γ) (τ : Fin 6 → D.Γ) (ρ : D.Γ →* D.Γ) (k : Fin 4 → D.Γ) : Prop :=
  (∀ κ : Port, ρ (around P κ) = k κ.1*β κ*(k κ.1)⁻¹) ∧
  ∀ e, ρ (bridge P e) = k (origin e).1*τ e*(k (target e).1)⁻¹

/-- The theorem of van Kampen for the decomposition into pairs of pants. The
boundary loops and crossings generate the group, and the relations of the
pairs of pants and of the cuffs are the only ones. -/
def VanKampen : Prop := ∀ (β : Port → D.Γ) (τ : Fin 6 → D.Γ),
  (∀ v, β (v,2)*β (v,1)*β (v,0) = 1) →
  (∀ e, τ e*β (target e)*(τ e)⁻¹ = (β (origin e))⁻¹) →
  (∃ ρ k, Carries P β τ ρ k) ∧
  ∀ ρ k ρ' k', Carries P β τ ρ k → Carries P β τ ρ' k' →
    ∃ u : D.Γ, ∀ x, ρ' x = u*ρ x*u⁻¹

theorem motion_back (J : Frames a) (x : D.Γ) (v : Sp) : (J.T x).L ((J.T x⁻¹).L v) = v := by
  rw [←J.mul,mul_inv_cancel]; exact J.one v

/-- The two boundary loops of a cuff are inverse to each other. -/
theorem cross_loop {κ ρ : Port} (e : nameAt c κ = nameAt c ρ) (d : κ.1 ≠ ρ.1) :
    (liftAt P κ*(liftAt P ρ)⁻¹)*around P ρ*(liftAt P κ*(liftAt P ρ)⁻¹)⁻¹ = (around P κ)⁻¹ := by
  set T := liftAt P κ*(liftAt P ρ)⁻¹
  refine same_motion J fun v => ?_
  have p := around_pow P ρ 1 ((J.T T⁻¹).L v)
  have q := around_pow P κ (-1) v
  rw [zpow_one] at p
  rw [zpow_neg_one] at q
  rw [J.mul,J.mul,p,motion_rolls,motion_back,join P e d,q,←e]
  have r := roll_neg (normalAt P κ) (l (rank (nameAt c κ))) v
  convert r using 2 <;> push_cast <;> ring

/-- The change of lift under the reflection of a pair of pants. -/
def shiftAt (κ : Port) : D.Γ := if κ.2 = 2 then around P (κ.1,0) else 1
/-- Which foot is on the seam of reflection. -/
def centre (s : Fin 3) : ℤ := if s = 1 then 0 else 1
def flipLoop (κ : Port) : D.Γ := shiftAt P κ*(around P κ)⁻¹*(shiftAt P κ)⁻¹
def flipBridge (e : Fin 6) : D.Γ := shiftAt P (origin e)*bridge P e*
  around P (target e)^(-centre (origin e).2-centre (target e).2)*(shiftAt P (target e))⁻¹

theorem flip_relation (v : Fin 4) : flipLoop P (v,2)*flipLoop P (v,1)*flipLoop P (v,0) = 1 := by
  have h := cyclic P v 0
  change around P (v,2)*around P (v,1)*around P (v,0) = 1 at h
  rw [mul_assoc] at h
  have h' := eq_inv_of_mul_eq_one_left h
  change around P (v,0)*(around P (v,2))⁻¹*(around P (v,0))⁻¹*(1*(around P (v,1))⁻¹*1⁻¹)*
    (1*(around P (v,0))⁻¹*1⁻¹) = 1
  rw [h']; group

theorem flip_cross (n : Primitive.Named g c q) (e : Fin 6) :
    flipBridge P e*flipLoop P (target e)*(flipBridge P e)⁻¹ = (flipLoop P (origin e))⁻¹ := by
  have o := opposite_ports n e
  have h := cross_loop P o.1 o.2
  change bridge P e*around P (target e)*(bridge P e)⁻¹ = _ at h
  have h' : bridge P e*(around P (target e))⁻¹*(bridge P e)⁻¹ = around P (origin e) := by
    have := congrArg (·⁻¹) h
    simpa [mul_assoc] using this
  unfold flipBridge flipLoop
  generalize -centre (origin e).2-centre (target e).2 = z
  calc _ = shiftAt P (origin e)*(bridge P e*(around P (target e))⁻¹*(bridge P e)⁻¹)*
        (shiftAt P (origin e))⁻¹ := by group
    _ = _ := by rw [h']; group

section Reflect
variable {P} {ρ : D.Γ →* D.Γ} {k : Fin 4 → D.Γ} (H : Carries P (flipLoop P) (flipBridge P) ρ k)
include H

theorem shift_image (κ : Port) : ρ (shiftAt P κ) = k κ.1*(shiftAt P κ)⁻¹*(k κ.1)⁻¹ := by
  unfold shiftAt; split
  · rw [H.1 (κ.1,0)]
    change k κ.1*(1*(around P (κ.1,0))⁻¹*1⁻¹)*(k κ.1)⁻¹ = _
    group
  · simp

/-- Applying the reflection twice changes only the base point. -/
theorem twice : Carries P (around P) (bridge P) (ρ.comp ρ) (fun v => ρ (k v)*k v) := by
  constructor
  · intro κ
    rw [MonoidHom.comp_apply,H.1,map_mul,map_mul,map_inv,flipLoop,map_mul,map_mul,map_inv,map_inv,
      shift_image H,H.1,flipLoop]
    group
  · intro e
    rw [MonoidHom.comp_apply,H.2,map_mul,map_mul,map_inv,flipBridge,map_mul,map_mul,map_mul,map_inv,
      map_zpow,shift_image H,shift_image H,H.1,H.2,flipBridge,flipLoop]
    simp only [conj_zpow]
    group

theorem automorphic (V : VanKampen P) (n : Primitive.Named g c q) : Function.Bijective ρ := by
  have o (e) := opposite_ports n e
  obtain ⟨_,U⟩ := V (around P) (bridge P) (P · |>.relation) (fun e => cross_loop P (o e).1 (o e).2)
  obtain ⟨u,hu⟩ := U (MonoidHom.id _) (fun _ => 1) _ _ ⟨fun _ => by simp,fun _ => by simp⟩ (twice H)
  have hu (x : D.Γ) : ρ (ρ x) = u*x*u⁻¹ := hu x
  constructor
  · intro x y e
    have := (hu x).symm.trans ((congrArg ρ e).trans (hu y))
    exact mul_left_cancel (mul_right_cancel this)
  · intro x
    exact ⟨ρ (u⁻¹*x*u),by rw [hu]; group⟩

/-- The image of a crossing, read in either direction. -/
theorem bridge_image (n : Primitive.Named g c q) (j p : ℕ) :
    let κ := Rim.source c j p
    let σ := Rim.sink c j p
    ρ (liftAt P κ*(liftAt P σ)⁻¹) = k κ.1*shiftAt P κ*(liftAt P κ*(liftAt P σ)⁻¹)*
      around P σ^(-centre κ.2-centre σ.2)*(shiftAt P σ)⁻¹*(k σ.1)⁻¹ := by
  have o := opposite_ports n (Rim.edgeNo c j p 0)
  have h := H.2 (Rim.edgeNo c j p 0)
  unfold Rim.source Rim.sink
  split
  · change ρ (bridge P _) = _
    rw [h,flipBridge]; simp only [bridge,mul_assoc]
  · set e := Rim.edgeNo c j p 0
    have r := cross_loop P o.1.symm o.2.symm
    have b : liftAt P (target e)*(liftAt P (origin e))⁻¹ = (bridge P e)⁻¹ := by
      unfold bridge; group
    dsimp only
    rw [b] at r ⊢
    rw [map_inv,h,flipBridge]
    set z := -centre (origin e).2-centre (target e).2
    have rz : (bridge P e)⁻¹*around P (origin e)^z*(bridge P e)⁻¹⁻¹ = (around P (target e))^(-z) := by
      rw [←conj_zpow,r,inv_zpow,zpow_neg]
    rw [show -centre (target e).2-centre (origin e).2 = z by simp only [z]; ring]
    have rz' : (bridge P e)⁻¹*around P (origin e)^z = (around P (target e))^(-z)*(bridge P e)⁻¹ := by
      rw [←rz]; group
    calc _ = k (target e).1*shiftAt P (target e)*((around P (target e))^(-z)*(bridge P e)⁻¹)*
          (shiftAt P (origin e))⁻¹*(k (origin e).1)⁻¹ := by group
      _ = _ := by rw [←rz']; simp only [mul_assoc]

theorem cuff_image {p : ℕ} (κ : Port) (e : nameAt c κ = p) :
    ∃ u : D.Γ, ρ (D.axis (rank p)) = u*(D.axis (rank p))⁻¹*u⁻¹ := by
  subst e
  have h := H.1 κ
  rw [flipLoop,around,map_mul,map_mul,map_inv,map_zpow] at h
  refine ⟨(ρ (liftAt P κ))⁻¹*k κ.1*shiftAt P κ*liftAt P κ,?_⟩
  set A := D.axis (rank (nameAt c κ))
  set G := liftAt P κ
  have h' : ρ A^signAt P κ = ((ρ G)⁻¹*k κ.1*shiftAt P κ*G)*A^(-signAt P κ)*
      ((ρ G)⁻¹*k κ.1*shiftAt P κ*G)⁻¹ := by
    calc _ = (ρ G)⁻¹*(ρ G*ρ A^signAt P κ*(ρ G)⁻¹)*ρ G := by group
      _ = _ := by rw [h]; group
  have s : signAt P κ = 1 ∨ signAt P κ = -1 := (P κ.1).sign κ.2
  rcases s with s|s
  · rw [s,zpow_one,zpow_neg_one] at h'; exact h'
  · rw [s,zpow_neg_one,neg_neg,zpow_one] at h'
    have := congrArg (·⁻¹) h'
    simpa [mul_assoc] using this
end Reflect

/-- The next gate of a circuit is in the same pair of pants and on the same seam. -/
def Gates (c : Mark.L) : Prop := (∀ p ∈ c, ∃ κ : Port, nameAt c κ = p) ∧
  ∀ j : Fin 7, ∀ p ∈ slots c j, let r := next (slots c j) p
    let ρ := Rim.sink c j p
    (Rim.source c j r = (ρ.1,ρ.2+1) ∧ Rim.depart c j p = 1 ∧ Rim.entry c j r = 0) ∨
    (Rim.source c j r = (ρ.1,ρ.2+2) ∧ Rim.depart c j p = 0 ∧ Rim.entry c j r = 1)
instance (c : Mark.L) : Decidable (Gates c) := by unfold Gates; infer_instance
theorem gates (n : Primitive.Named g c q) : Gates c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- The change of lift at a foot. -/
def footShift (κ : Port) (b : ℤ) : D.Γ := shiftAt P κ*around P κ^(centre κ.2-b)

/-- It depends only on the seam that ends at the foot. -/
theorem same_shift (v : Fin 4) (s : Fin 3) : footShift P (v,s+1) 0 = footShift P (v,s) 1 := by
  have h := cyclic P v 0
  change around P (v,2)*around P (v,1)*around P (v,0) = 1 at h
  fin_cases s
  · change (1:D.Γ)*around P (v,1)^(0-0:ℤ) = 1*around P (v,0)^(1-1:ℤ); simp
  · change around P (v,0)*around P (v,2)^(1-0:ℤ) = 1*around P (v,1)^(0-1:ℤ)
    rw [mul_assoc] at h
    rw [eq_inv_of_mul_eq_one_left h]; group
  · change (1:D.Γ)*around P (v,0)^(1-0:ℤ) = around P (v,0)*around P (v,2)^(1-1:ℤ); simp

theorem collar_around (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) (j : Fin 7) {p : ℕ} (hp : p ∈ slots c j) :
    ((pantsTemplate P F.1).connector n m).collar j p = around P (Rim.source c j p) := by
  obtain ⟨L,hL,_⟩ := F.2
  have s₁ := (port_names n j p hp).1
  have dr := port_direction P L (((turns n).2.2 j).2 _ hp) s₁ (Joint.ends n j p hp).2.1
    (signedDir F.1 (Labels.unitProduct n m hp)) (hL j _ hp)
  change (liftAt P (Rim.source c j p)*D.axis (rank p)^(R*directions n m p)*
    (liftAt P (Rim.source c j p))⁻¹)^(-flow c j p) = _
  rw [conj_zpow,←zpow_mul,around,s₁,dr]
  congr 3; ring

/-- Every circuit goes to its mirror image. -/
def mirrored (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) {ρ : D.Γ →* D.Γ} {k : Fin 4 → D.Γ}
    (H : Carries P (flipLoop P) (flipBridge P) ρ k) (j : Fin 7) :
    let B := (pantsTemplate P F.1).connector n m
    Stitch B j (fun _ => -Strip.base j) (fun p => ρ (B.arc j p)) (fun p => ρ (B.seam j p)) := by
  intro B
  let w := slots c j
  let A := fun p => k (Rim.source c j p).1*footShift P (Rim.source c j p) (Rim.entry c j p)
  let Z := fun p => k (Rim.sink c j p).1*footShift P (Rim.sink c j p) (Rim.depart c j p)
  refine ⟨fun r => A (r.headD (w.headD 0)),Z,?_,?_,?_⟩
  · change A (w.headD (w.headD 0)) = A (w.headD 0)
    cases w <;> rfl
  · intro b p r h
    have hp : p ∈ slots c j := by rw [h]; simp
    have e : B.collar j p = around P (Rim.source c j p) := collar_around P n m F j hp
    have nm := port_names n j p hp
    have cl := cross_loop P (nm.1.trans nm.2.symm) (Joint.ends n j p hp).2.1
    have im := bridge_image H n j p
    have off := Rim.offset n j.isLt hp
    dsimp only at im ⊢
    rw [e]
    change ρ (around P (Rim.source c j p)^Rim.correction c j p*
      (liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹))*
      (k (Rim.sink c j p).1*(shiftAt P (Rim.sink c j p)*around P (Rim.sink c j p)^_)) =
      k (Rim.source c j p).1*(shiftAt P (Rim.source c j p)*around P (Rim.source c j p)^_)*
      (_*(around P (Rim.source c j p)^Rim.correction c j p*
        (liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹)))
    rw [map_mul,map_zpow,H.1,flipLoop,im]
    set X := around P (Rim.source c j p)
    set Y := around P (Rim.sink c j p)
    set T := liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹
    have pw (z : ℤ) : T*Y^z = X^(-z)*T := by
      have : (T*Y*T⁻¹)^z = X⁻¹^z := by rw [cl]
      rw [conj_zpow,inv_zpow,←zpow_neg] at this
      rw [←this]; group
    simp only [conj_zpow]
    set z := Rim.correction c j p
    set d := Rim.depart c j p
    set e₀ := Rim.entry c j p
    set s := centre (Rim.source c j p).2
    set t := centre (Rim.sink c j p).2
    calc _ = k (Rim.source c j p).1*shiftAt P (Rim.source c j p)*X^(-z)*(T*Y^(-s-d)) := by
          rw [show Y^(-s-d) = Y^(-s-t)*Y^(t-d) by rw [←zpow_add]; congr 1; ring]; group
      _ = k (Rim.source c j p).1*shiftAt P (Rim.source c j p)*(X^(-z)*X^(-(-s-d)))*T := by
          rw [pw]; group
      _ = k (Rim.source c j p).1*shiftAt P (Rim.source c j p)*(X^(s-e₀)*X^(-Strip.base j)*X^z)*T := by
          rw [←zpow_add,←zpow_add,←zpow_add]
          congr 3; linarith only [off]
      _ = _ := by
          change _ = k (Rim.source c j p).1*(shiftAt P (Rim.source c j p)*X^(s-e₀))*
            (X^(-Strip.base j)*(X^z*T))
          simp only [mul_assoc]
  · intro b p r h
    have hp : p ∈ slots c j := by rw [h]; simp
    have nx : next (slots c j) p = r.headD (w.headD 0) := by
      rw [next,suffix _ (((Strip.check n).1 j).1) b p r h,List.tail_cons]
    have gt := (gates n).2 j p hp
    dsimp only at gt ⊢
    rw [nx] at gt
    change ρ 1*A (r.headD (w.headD 0)) = Z p*1
    rw [map_one,one_mul,mul_one]
    simp only [A,Z]
    rcases gt with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · rw [h₁,h₂,h₃,same_shift]
    · have t := same_shift P (Rim.sink c j p).1 ((Rim.sink c j p).2+2)
      rw [(three _).2.1] at t
      rw [h₁,h₂,h₃,←t]

/-- Automorphisms of a surface group act on first homology and preserve the
intersection form up to one sign. -/
def FormUpToSign (D : Weave.Deck C.surface) : Prop := ∀ ρ : D.Γ ≃* D.Γ,
  ∃ H : Coordinates →+ Coordinates, (∀ v, H (D.ab v) = D.ab (ρ v)) ∧
    ∃ ε : ℤ, Mark.Sign ε ∧ ∀ v w, form (H v) (H w) = ε*form v w

theorem reflected (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) (V : VanKampen P) (S : FormUpToSign D)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) :
    Nonempty (MirrorWords ((pantsTemplate P F.1).connector n m)) := by
  obtain ⟨⟨ρ,k,H⟩,_⟩ := V (flipLoop P) (flipBridge P) (flip_relation P) (flip_cross P n)
  have bij := automorphic H V n
  obtain ⟨Q,ind,ε,hε,hQ⟩ := S (MulEquiv.ofBijective ρ bij)
  have ind : ∀ v, Q (D.ab v) = D.ab (ρ v) := ind
  let B := (pantsTemplate P F.1).connector n m
  have cuffs (p : ℕ) (hp : p ∈ c) : ∃ u : D.Γ, ρ (D.axis (rank p)) = u*(D.axis (rank p))⁻¹*u⁻¹ := by
    obtain ⟨κ,e⟩ := (gates n).1 p hp
    exact cuff_image H κ e
  have sideFlip (p : ℕ) (hp : p ∈ c) : Q (B.side p) = -B.side p := by
    obtain ⟨u,h⟩ := cuffs p hp
    have e : D.ab (D.axis (rank p)) = C.surface.v (rank p) := D.axial _
    rw [Connector.side,←e,map_zsmul,ind,h,D.ab_conj,Weave.Deck.ab,Weave.Deck.ab]
    simp
  -- one crossing curve decides the sign
  obtain ⟨t,ht,tc,jt⟩ := (routeFacts n).1 0
  have hw := (routeFacts n).2.1 (circuitOf c t)
  obtain ⟨p,r,hpr⟩ := List.exists_cons_of_ne_nil hw
  have hp : p ∈ itineraryOf c t := by
    change p ∈ slots c (circuitOf c t); rw [hpr]; simp
  have pc : p ∈ c := ((turns n).2.2 (circuitOf c t)).2 p hp
  let hex := (pantsCut P n m F).hex F sys short
  have T : Transit a B t := localTransit n (signedDir F.1 (dir_unit n m ht))
    (fun _ hk => (hex.sliding sys short ht tc hk).place)
  have inc := T.incidence J n m ht tc pc
  set j := circuitOf c t
  have mir := (mirrored P n m F H j).compare
  have sf := Labels.sum_form n m ht tc hp
  have ne : form (D.ab (B.start j)) (B.side p) ≠ 0 := by
    rw [inc]
    intro z
    have dt := T.sign
    have dp := B.sign p pc
    have z' : T.dir*(B.dir p*form (C.v (rank t)) (C.v (rank p))) = 0 := by
      rw [←z,Connector.side]
      change _ = form (T.dir • C.v (rank t)) (B.dir p • C.v (rank p))
      rw [map_zsmul form,map_zsmul]; simp [mul_comm,mul_left_comm]
    have nz {e : ℤ} (h : Mark.Sign e) : e ≠ 0 := by rcases h with rfl|rfl <;> decide
    have f₀ := (mul_eq_zero.mp ((mul_eq_zero.mp z').resolve_left (nz dt))).resolve_left (nz dp)
    rw [f₀,mul_zero] at sf
    exact nz (Labels.unitProduct n m hp) sf.symm
  have im : form (Q (D.ab (B.start j))) (B.side p) = form (D.ab (B.start j)) (B.side p) := by
    have e : ρ (B.start j) = route (fun p => ρ (B.arc j p)*ρ (B.seam j p)) (slots c j) := by
      simp only [Connector.start,route,map_list_prod,List.map_map,Function.comp_def,
        Connector.segment,map_mul]
    rw [ind,e,mir,D.ab_conj,Connector.start]
    exact B.noTwist m _ _ p pc _ (((Strip.check n).1 j).2.1)
  have ev := hQ (D.ab (B.start j)) (B.side p)
  rw [sideFlip p pc,map_neg,im] at ev
  have ε₁ : ε = -1 := by
    rcases hε with h|h
    · rw [h,one_mul] at ev; exact absurd (by omega) ne
    · exact h
  subst ε₁
  exact ⟨Flip.words {
    reflect := ρ, H := Q, induced := ind
    anti := fun v w => by rw [hQ]; ring
    cuff := cuffs
    turn := fun j hj => mirrored P n m F H ⟨j,hj⟩ }⟩

#print axioms automorphic
#print axioms mirrored
#print axioms reflected
end
end Klein.Pants.Weave.Paving.Joint
