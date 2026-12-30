import FourteenDegreeBase
import Mathlib.Tactic.Ring

/-! The first six marked coordinates are positive half-lengths and
the other six are real twists. The segment lies in this product
domain, so the global coordinate theorem supplies the entire path. -/
namespace Klein
open Set
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

def CuffDomain : Set (Fin 12 → ℝ) :=
  {z | ∀ i : Fin 12, i.val < 6 → 0 < z i}

structure FenchelNielsen (M : Type) where
  coord : M → Fin 12 → ℝ
  marked : Function.Injective coord
  range : Set.range coord = CuffDomain

namespace FenchelNielsen
variable {M : Type} (C : FenchelNielsen M) (p q : M)

theorem valid (p : M) : C.coord p ∈ CuffDomain :=
  C.range ▸ (show C.coord p ∈ Set.range C.coord from ⟨p,rfl⟩)

theorem domain {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • C.coord p + s • C.coord q ∈ CuffDomain := by
  intro i hi
  change 0 < (1 - s) * C.coord p i + s * C.coord q i
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,sub_zero,one_mul,zero_mul,add_zero]
    exact C.valid p i hi
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hs.2) (C.valid p i hi).le)
    (mul_pos h (C.valid q i hi))

theorem realize {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ m, C.coord m = (1 - s) • C.coord p + s • C.coord q := by
  change (1 - s) • C.coord p + s • C.coord q ∈ Set.range C.coord
  rw [C.range]
  exact C.domain p q hs

open Classical in
def path (s : ℝ) : M :=
  if h : s ∈ Icc (0 : ℝ) 1 then (C.realize p q h).choose else p

theorem straight (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    C.coord (C.path p q s) = (1 - s) • C.coord p + s • C.coord q := by
  rw [path,dif_pos hs]
  exact (C.realize p q hs).choose_spec

theorem start : C.path p q 0 = p := by
  apply C.marked
  rw [C.straight p q 0 ⟨le_rfl,zero_le_one⟩,sub_zero,one_smul,zero_smul,add_zero]

theorem finish : C.path p q 1 = q := by
  apply C.marked
  rw [C.straight p q 1 ⟨zero_le_one,le_rfl⟩,sub_self,zero_smul,one_smul,zero_add]

/-- The expression on the right is exactly Box.Tetra.seg in PathRoute. -/
theorem segment (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    C.coord (C.path p q s) =
      fun i => C.coord p i + (C.coord q i - C.coord p i) * s := by
  rw [C.straight p q s hs]
  funext i
  change (1 - s) * C.coord p i + s * C.coord q i = _
  ring

#print axioms domain
#print axioms start
#print axioms finish
#print axioms segment
end FenchelNielsen
end
end Klein
