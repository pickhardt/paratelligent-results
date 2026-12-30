import JGIntegral

/-! # Paths on the dual graph and insertion of full peripheral turns -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Strip

def index (j : ℕ) := if j < 4 then j*3 else j+8

def slots (c : Mark.L) (j : ℕ) :=
  (List.range (count (index j))).map (here c (index j))

def Checks (c : Mark.L) :=
  (∀ j : Fin 7, (slots c j).Nodup ∧ slots c j ⊆ c ∧
    ∀ p ∈ c, p ∉ slots c j → flow c j p = 0) ∧
  (∀ i : Fin 15, slots c (which i) = (List.range (count i)).map (here c i))

instance : Decidable (Checks c) := by unfold Checks;infer_instance

theorem check (n : Primitive.Named g c q) : Checks c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

def base (j : ℕ) : ℤ := if j<4 then 1 else 0

def spin (j : ℕ) (r : Lift) (p : ℕ) := (r p - base j)/2

theorem parity {j : ℕ} {r : Lift} (ok : Legal c j r) (p : ℕ) (hp : p ∈ c) :
    r p = base j + 2*spin j r p := by
  have h := ok p hp
  by_cases hi : j < 4
  · rw [if_pos hi] at h
    obtain ⟨k,hk⟩ := h
    unfold spin base
    rw [if_pos hi]
    omega
  · rw [if_neg hi] at h
    obtain ⟨k,hk⟩ := h
    unfold spin base
    rw [if_neg hi]
    omega

theorem reverse {j : ℕ} {r : Lift} (ok : Legal c j r) (p : ℕ) (hp : p ∈ c) :
    spin j (-r) p = -(base j) - spin j r p := by
  have h := parity ok p hp
  unfold spin at *
  simp only [Pi.neg_apply]
  omega

theorem update (j : ℕ) (r : Lift) (p : ℕ) (k : ℤ) :
    spin j (Function.update r p (r p + 2*k)) p = spin j r p + k := by
  simp only [spin,Function.update_self]
  omega

theorem not_here (j : ℕ) (r : Lift) (p : ℕ) (k : ℤ) (t : ℕ) (ht : t ≠ p) :
    spin j (Function.update r p (r p + 2*k)) t = spin j r t := by
  simp only [spin,Function.update_of_ne ht]

#print axioms check
end Strip

end
end Klein.Pants.Weave

