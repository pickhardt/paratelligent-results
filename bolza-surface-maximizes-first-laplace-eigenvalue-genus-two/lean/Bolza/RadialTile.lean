import RadialFamilies
import Mathlib.Data.Complex.Norm

/-! Scalar quasimode families on the base tile. An angular label is either
none (real part) or a positive residue r for the signed imaginary part,
with the negative sign on frequencies congruent to -r modulo eight. -/

namespace Bolza.Radial
noncomputable section
set_option maxHeartbeats 2000000

abbrev Channel := Option ℕ × Block

inductive Family where
  | T | U | E

def Family.entries : Family → List Channel
  | .T => [(none,T1),(some 2,T1),(none,T3)]
  | .U => [(none,U01),(some 1,U01),(none,U23),(some 3,U23)]
  | .E => [(none,E1),(none,E2)]

def Family.idx : Family → ℤ
  | .T => lT
  | .U => lU
  | .E => lE

def angular (r : Option ℕ) (m : ℕ) (z : ℂ) : ℝ :=
  match r with
  | none => (z^m).re
  | some j => if m % 8 = j then (z^m).im else -(z^m).im

theorem angular_le (r : Option ℕ) (m : ℕ) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    |angular r m z| ≤ 1 := by
  have h : ‖z^m‖ ≤ 1 := by
    rw [Complex.norm_pow]
    exact pow_le_one₀ (norm_nonneg z) (by nlinarith)
  cases r with
  | none => exact (Complex.abs_re_le_norm _).trans h
  | some j =>
    simp only [angular]
    split
    · exact (Complex.abs_im_le_norm _).trans h
    · rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans h

def channel (f : ℕ → ℤ → ℕ → ℝ → ℝ) (r : Option ℕ) (p : Block) (z : ℂ) : ℝ :=
  (p.map fun q => angular r q.1 z * f q.1 q.2 24 (‖z‖^2)).sum

def Family.field (t : Family) (z : ℂ) : List ℝ :=
  t.entries.map fun w => channel (expansion t.idx) w.1 w.2 z

def envelope (l : ℤ) (p : List Channel) (z : ℂ) : ℝ :=
  (p.map fun w => |channel (residual l) w.1 w.2 z|).sum

theorem channel_bound (l : ℤ) (r : Option ℕ) (p : Block) (ok : test l p = true)
    (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    |channel (residual l) r p z| ≤ (p.length:ℝ)*(1/10^12) := by
  induction p with
  | nil => simp [channel]
  | cons w p ih =>
    simp only [test,List.all_cons,Bool.and_eq_true] at ok
    have u := ih ok.2
    have v := mul_le_mul (angular_le r w.1 z hz)
      (residual_bound l w.1 w.2 ok.1 (sq_nonneg ‖z‖) hz) (abs_nonneg _) zero_le_one
    rw [← abs_mul] at v
    unfold channel at u ⊢
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith only [u,v])

theorem envelope_bound (l : ℤ) (p : List Channel)
    (ok : test l (p.flatMap Prod.snd) = true) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    envelope l p z ≤ ((p.flatMap Prod.snd).length:ℝ)*(1/10^12) := by
  induction p with
  | nil => simp [envelope]
  | cons w p ih =>
    simp only [List.flatMap_cons,test,List.all_append,Bool.and_eq_true] at ok
    have u := channel_bound l w.1 w.2 ok.1 z hz
    have v := ih ok.2
    unfold envelope at v ⊢
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.cast_add,add_mul]
    exact add_le_add u v

theorem Family.checked (t : Family) : test t.idx (t.entries.flatMap Prod.snd) = true := by
  cases t
  · exact testT
  · exact testU
  · exact testE

theorem Family.tile_bound (t : Family) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    envelope t.idx t.entries z ≤ 0.0000000001 := by
  have count : (t.entries.flatMap Prod.snd).length ≤ 40 := by cases t <;> decide
  have count' : ((t.entries.flatMap Prod.snd).length:ℝ) ≤ 40 := by exact_mod_cast count
  exact (envelope_bound _ _ t.checked z hz).trans (by linarith only [count'])

#print axioms Family.tile_bound
end
end Bolza.Radial
