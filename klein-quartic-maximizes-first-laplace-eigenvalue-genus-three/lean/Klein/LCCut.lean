import LCBigons
import LCPieces

/-! # Cutting along a multicurve

For the two banks of a cut edge, join fixed paths to a common base.
The resulting loop has odd crossing parity precisely when the
distances of the two regions from the base have equal parity. Thus
a null multicurve gives a coloring without a supplied separation. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Cycles
variable (a : Cycles l)
def embedded (c : L) := (∀ i ∈ c, Set.InjOn (a.path i) (Set.Ico 0 (l i))) ∧
    ∀ i ∈ c, ∀ j ∈ c, i ≠ j → ∀ r s, a.path i r ≠ a.path j s

theorem embed {rank : ℕ → ℕ} {c : L}
    (s : ∀ i ∈ c, a.surface.simple (rank i))
    (d : ∀ i ∈ c, ∀ j ∈ c, a.surface.meet (rank i) (rank j) = 0) :
    a.embedded (c.map rank) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact s j hj
  intro i hi j hj ne r t eq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  have h := (a.surface.incidence _ _ ne).mpr ⟨r,t,eq⟩
  exact (Nat.ne_of_gt h) (d u hu w hw)
end Cycles

theorem null_test {v : ℕ → Coordinates} {c : L} (n : Null v c) (y : Coordinates) :
    intersection y (c.map v).sum % 2 = 0 := by
  have h (i : Fin 6) : (c.map v).sum i % 2 = 0 := by
    have e (s : L) : (s.map v).sum i = (s.map (fun j => v j i)).sum := by
      induction s with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [e]
    exact n i
  have k (i : Fin 6) (x : ℤ) : 2 ∣ x * (c.map v).sum i :=
    dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (h i)) x
  unfold intersection
  exact Int.emod_eq_zero_of_dvd (dvd_add (dvd_add (dvd_sub (k _ _) (k _ _))
    (dvd_sub (k _ _) (k _ _))) (dvd_sub (k _ _) (k _ _)))

structure Dual (v : ℕ → Coordinates) (c : L) where
  adjacent : ℕ → Bool → ℕ
  steps : ℕ → ℕ
  cycle : ℕ → Coordinates
  pairing : ∀ i ∈ c, intersection (cycle i) (c.map v).sum % 2 =
    ((steps (adjacent i false) : ℤ)+1+(steps (adjacent i true) : ℤ)) % 2

namespace Dual
variable {v : ℕ → Coordinates} {c : L} (d : Dual v c)
def color (x : ℕ) := decide (d.steps x % 2 = 0)

def valid (b : ℕ → Bool) := ∀ i ∈ c, b (d.adjacent i false) ≠ b (d.adjacent i true)

theorem two (n : Null v c) : d.valid d.color := by
  intro i hi
  have h := d.pairing i hi
  rw [null_test n] at h
  simp only [color,ne_eq,decide_eq_decide]
  omega
end Dual
#print axioms Dual.two

end Lifted
end
end Klein.Primitive
