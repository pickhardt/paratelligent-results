import HDShift

/-! # Parity of the seam-foot offsets

At a triangle crossing use the quadrilateral feet as origins on
both sides of the cuff. Exactly one end switches its adjacent edge,
so the lifted displacement is odd in half-turn units. The incidence
test uses the same binary crossings as the pants reconstruction. -/
namespace Klein.Pants
open Box.Tetra Mark
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def switched (c : L) (w : ℕ) (a : Fin 4) (j : ℕ) : ℤ :=
  if Pf.cross w (name c (edge (3*a.val) j)) then 0 else 1

def difference (c : L) (w : ℕ) (a : Fin 4) (j : ℕ) : ℤ :=
  switched c w a (j+1) - switched c w a (j+2)

/-- Extra full turns absorb any change in the convention for lifting
a half circumference. The comparison quadrilateral can vary by cuff. -/
def Feet (c q : L) (a : Fin 4) (r : ℕ → ℤ) : Prop :=
  ∀ j < 3, ∃ w ∈ q, Pf.cross w (name c (edge (3*a.val) j)) = true ∧
    ∃ k : ℤ, r j = 2*k + difference c w a j

def TestFeet (c q : L) : Prop :=
  ∀ a : Fin 4, ∀ j : Fin 3, ∀ w ∈ q, Pf.cross w (name c (edge (3*a.val) j.val)) = true →
    difference c w a j.val = 1 ∨ difference c w a j.val = -1

instance (c q : L) : Decidable (TestFeet c q) := by unfold TestFeet; infer_instance

variable {g c q : L} {a : Fin 4} {r : ℕ → ℤ}
theorem Named.feet (h : Named g c q) : TestFeet c q := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem Feet.allowed (p : Feet c q a r) (h : Named g c q) : Allowed (3*a.val) r := by
  simp only [Allowed,count,if_pos (by omega : 3*a.val < 12)]
  intro j hj
  obtain ⟨w,hw,cross,k,e⟩ := p j hj
  rcases h.feet a ⟨j,hj⟩ w hw cross with z|z
  · exact ⟨k,by rw [e]; change difference c w a j = 1 at z; omega⟩
  · exact ⟨k-1,by rw [e]; change difference c w a j = -1 at z; omega⟩

#print axioms Feet.allowed
end Klein.Pants
