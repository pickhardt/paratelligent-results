import LBSlice
/-! # Orientation of the rotation in the radial matching

For the Fourier coefficient zeta=exp(-2πi/7), conjugating the disk
coordinate across the ray at π/7 multiplies the conjugate by zeta⁶.
The resulting index permutation is i ↦ 1-i. -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def u (s : Wall) := if s=0 then 6 else 0
def ray (s : Wall) := ζ ^ u s

def offset (n i : ℕ) (b : Bool) :=
  if (modes[n]?.getD (0,false)).2 then 0 else
  freq n * (if b then 7-i else i)%7

def active (n i : ℕ) := ((modes[n]?.getD (0,false)).2 == (i == 7))

theorem entry (n i : ℕ) (b : Bool) : Trial.vector b i n =
    if active n i then ζ ^ offset n i b else 0 := by
  simp only [Trial.vector,active,offset,ζ,freq]
  split
  · split <;> simp
  · rfl

set_option maxHeartbeats 60000000 in
theorem congruences : ∀ s : Wall, s ≠ 2 → ∀ i : Fin 8, ∀ n : Fin 79,
    let k := ((side s).perm i).1
    ((side s).perm i).2 = 0 ∧ active n k = active n i ∧
    (active n i = true →
      (offset n k false + u s*freq n)%7 = (offset n i true)%7 ∧
      (offset n k true)%7 = (offset n i false + u s*freq n)%7) := by decide +kernel

theorem mode_relation (s : Wall) (hs : s ≠ 2) (i : Fin 8) (n : ℕ) (hn : n < 79) :
    let j := ((side s).perm i).1
    Trial.vector false j n * ray s ^ freq n = Trial.vector true i n ∧
    Trial.vector true j n = Trial.vector false i n * ray s ^ freq n := by
  obtain ⟨_,a,d⟩ := congruences s hs i ⟨n,hn⟩
  dsimp only at a d ⊢
  simp only [entry,a]
  by_cases h : active n i
  · simp only [if_pos h,ray,← pow_mul,← pow_add]
    exact ⟨(rootReduce _).symm.trans (by rw [(d h).1,rootReduce]),
      (rootReduce _).symm.trans (by rw [(d h).2,rootReduce])⟩
  · simp [h]

theorem wrong_sign :
    let j := ((⟨1,1,0,6⟩ : Column.G).perm 0).1
    Trial.vector false j 2 * ray 0 ^ freq 2 ≠ Trial.vector true 0 2 := by
  change ζ ^ 6 * (ζ ^ 6)^1 ≠ ζ ^ 0
  rw [pow_one,←pow_add,←rootReduce]
  exact distinct 3 5 (by decide)

#print axioms mode_relation
#print axioms wrong_sign

end
end Klein.Stability.Tiles.Atlas

