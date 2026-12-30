import LCDeck
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Primitive closed curves with an oriented exponential chart -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

structure Family (l : ℕ → ℝ) extends Cover l where
  path : ℕ → ℝ → Point
  positiveLength : ∀ i, 0 < l i
  primitive : ∀ i, Function.Periodic (path i) (l i)
  tangent : ℕ → ℝ → V
  speed : ∀ i x, unit (tangent i x)
  exponential : ∀ i x t, proj (path i x) (ray t (tangent i x)) = path i (x+t)
  transverse : ∀ i j, i ≠ j → ∀ x y, path i x = path j y → det (tangent i x) (tangent j y) ≠ 0
  proper : ∀ b, {i | l i < b}.Finite

namespace Family
variable (a : Family l)

theorem inPeriod (i : ℕ) (r : ℝ) :
    ∃ s ∈ Set.Ico (0:ℝ) (l i), a.path i s = a.path i r := by
  have h := a.positiveLength i
  exact ⟨_,toIcoMod_mem_Ico' h r,(a.primitive i).sub_zsmul_eq _⟩

def hits (i j : ℕ) : Set V := {p | i ≠ j ∧ p.1 ∈ Set.Ico 0 (l i) ∧
    p.2 ∈ Set.Ico 0 (l j) ∧ a.path i p.1 = a.path j p.2}
def sign (i j : ℕ) (p : V) : ℤ :=
  if 0 < det (a.tangent i p.1) (a.tangent j p.2) then 1 else -1

include a in
theorem escape (b : ℝ) : ∃ i, b ≤ l i := by
  by_contra! d
  exact Set.infinite_univ ((a.proper b).subset (fun i _ => d i))

theorem displacement (i : ℕ) (r t : ℝ) (h : 0 < t) (e : a.path i r = a.path i (r+t)) :
    Displaces l (cosh t) := by
  have u : a.proj (a.path i r) base = a.path i r := by
    simpa [base,ray] using a.exponential i r 0
  have v := a.toCover.motion baseOk (valid (a.speed i r) t)
    (u.trans (e.trans (a.exponential i r t).symm)) (far h)
  simpa [lor,base,dot,ray] using v

theorem loops (i : ℕ) (r s : ℝ) (h : 0 ≤ r) (k : r < s) (w : s < l i)
    (e : a.path i r = a.path i s) :
    Displaces l (cosh (s-r)) ∧ Displaces l (cosh (l i - (s-r))) := by
  refine ⟨a.displacement i r _ (sub_pos.mpr k) ?_,a.displacement i s _ (by linarith) ?_⟩
  · rwa [add_sub_cancel]
  · rw [show s+(l i-(s-r))=r+l i by ring,a.primitive]
    exact e.symm

#print axioms loops
end Family

end Lifted
end
end Klein.Primitive
