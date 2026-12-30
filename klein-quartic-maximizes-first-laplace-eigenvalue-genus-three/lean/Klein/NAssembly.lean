import NCircuit

/-! # The cut surface
The frames and the loop relations of all circuits, from the four pairs of pants. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Primitive Primitive.Lifted Strip Hexagonal Hex Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 56000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

def Named2 (c : Mark.L) : Prop := ∀ j : Fin 7, ∀ p ∈ slots c j,
  nameAt c (Rim.source c j p) = p ∧ nameAt c (Rim.sink c j p) = p
instance (c : Mark.L) : Decidable (Named2 c) := by unfold Named2; infer_instance
theorem port_names (n : Primitive.Named g c q) : Named2 c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

variable (P : ∀ v, Pant J label v fun s => rank (cuffOf c v s))

theorem circuit_loops (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (hR : Mark.Sign R) (j : Fin 7) (k : ℕ) (hk : k ∈ slots c j) :
    let p := prev (slots c j) k
    let B := (pantsTemplate P hR).connector n m
    Nonempty (Loop D c rank p k ((B.segment j p)⁻¹*B.arm j p) (B.arm j k)) := by
  intro p B
  have hp : p ∈ slots c j := (rotates n j k hk).2.2
  have po := prev_other n j hk
  have one : (Rim.sink c j p).1 = (Rim.source c j k).1 := (by_pant n j hp hk).mpr po.2.symm
  have e₁ := (port_names n j p hp).2
  have e₀ := (port_names n j p hp).1
  have e₂ := (port_names n j k hk).1
  rcases hs : Rim.sink c j p with ⟨v,s⟩
  rcases ht : Rim.source c j k with ⟨v',t⟩
  rw [hs,ht] at one
  change v = v' at one
  subst one
  rw [hs] at e₁
  rw [ht] at e₂
  have st : s ≠ t := by rintro rfl; exact po.1 (e₁.symm.trans e₂)
  obtain ⟨X⟩ := pant_loop P n v st (-(signAt P (Rim.source c j p)*Rim.correction c j p))
  have e₁ : cuffOf c v s = p := e₁
  have e₂ : cuffOf c v t = k := e₂
  have lft : (B.segment j p)⁻¹*B.arm j p =
      liftAt P (v,s)*D.axis (rank p)^(-(signAt P (Rim.source c j p)*Rim.correction c j p)) := by
    change (around P (Rim.source c j p)^Rim.correction c j p*
      (liftAt P (Rim.source c j p)*(liftAt P (Rim.sink c j p))⁻¹)*1)⁻¹*liftAt P (Rim.source c j p) = _
    rw [hs,around,conj_zpow,←zpow_mul,e₀]; group
  have rgt : B.arm j k = liftAt P (v,t) := by
    change liftAt P (Rim.source c j k) = _
    rw [ht]
  rw [lft,rgt]
  rw [e₁,e₂] at X
  exact ⟨X⟩

theorem half_lengths (n : Primitive.Named g c q) (k : Fin 12) (hk : k.val < 6) :
    2*coordinates P n k = l (rank (name c k.val)) := by
  rw [coordinates,if_pos hk]; ring

theorem coordinates_domain (n : Primitive.Named g c q) :
    coordinates P n ∈ CuffDomain := by
  intro i hi
  rw [coordinates,if_pos hi]; exact half_pos (C.positiveLength _)

/-- The cut surface with its frames. -/
def pantsCut (n : Primitive.Named g c q) (m : Match C.surface g c q rank) {R : ℤ}
    (F : Follows (J := J) n m label R) : LoopCut J n m (coordinates P n) R where
  template := pantsTemplate P F.1
  oriented := rfl
  panels j := Classical.choice (circuit P n m F j)
  lengths := half_lengths P n
  loops j k hk := Classical.choice (circuit_loops P n m F.1 j k hk)

#print axioms pantsCut
end
end Klein.Pants.Weave.Paving.Joint
