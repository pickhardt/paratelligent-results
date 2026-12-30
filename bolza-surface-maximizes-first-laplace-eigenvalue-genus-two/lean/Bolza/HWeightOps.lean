import MomentBase
import MomentQCast
import TwentyAxesAngular
import TwentyPerm
import WCenterRaw

/-! The signed permutation representation on the three quadratic rows and
its compatibility with the two generators fixing the disk center. -/
namespace Bolza.Quasi.Surface.Rows
open Mirrors Moment Mirror
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

theorem odd_rel : Relations (State.odd 0) (State.odd 1) (State.odd 2) := by
  have h₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₁ : (2 : Fin 3) ≠ 1 := by decide
  constructor <;> intro v <;> funext j <;> fin_cases j <;>
    norm_num [State.odd,h₀,h₁,third] <;> rfl

abbrev run := Flag.run State.odd

theorem step_row (i j : Fin 3) :
    ∃ m, (∀ v, State.odd i v j = v m) ∨ (∀ v, State.odd i v j = -v m) := by
  fin_cases i <;> fin_cases j <;> first
   | exact ⟨0,Or.inl fun _ => rfl⟩
   | exact ⟨0,Or.inr fun _ => rfl⟩
   | exact ⟨1,Or.inl fun _ => rfl⟩
   | exact ⟨1,Or.inr fun _ => rfl⟩
   | exact ⟨2,Or.inl fun _ => rfl⟩
   | exact ⟨2,Or.inr fun _ => rfl⟩

theorem row (w : Word) (j : Fin 3) :
    ∃ m, (∀ v, run w v j = v m) ∨ (∀ v, run w v j = -v m) := by
  induction w generalizing j with
  | nil => exact ⟨j,Or.inl fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨k,h⟩ := step_row i j
    obtain ⟨m,u⟩ := ih k
    use m
    change (∀ v, State.odd i (run w v) j = _) ∨ (∀ v, State.odd i (run w v) j = _)
    rcases h with h|h <;> rcases u with u|u <;> simp only [h,u,neg_neg] <;> simp

theorem map_run (w : Word) (v : Fin 3 → ℂ) (f : ℂ → ℂ) (h : ∀ z, f (-z) = -f z) :
    run w (fun j => f (v j)) = fun j => f (run w v j) := by
  funext j
  obtain ⟨m,a|a⟩ := row w j <;> rw [a,a]
  all_goals simp only [h]

def raw (z : ℂ) (j : Fin 3) := Cert.beltrami z j.val

theorem raw_continuous (j : Fin 3) : Continuous (fun z => raw z j) := by
  have h : Continuous (fun z : ℂ => Q.component (fun n => z^n) j.val) :=
    continuous_iff_continuousAt.mpr fun z => (QCenter.analytic_polynomial j.val z).continuousAt
  exact (Complex.continuous_ofReal.comp (by fun_prop :
    Continuous (fun z : ℂ => (1-‖z‖^2)^2/4))).mul h.star

private theorem star_block (z : ℂ) (m : ℕ) (a : List ℤ) :
    Q.block (fun n => (star z)^n) m a = star (Q.block (fun n => z^n) m a) := by
  induction a generalizing m with
  | nil => simp [Q.block]
  | cons d a ih =>
    rw [Q.block,Q.block,ih,star_add,star_mul',star_pow]
    rw [show star (Q.decimal d:ℂ) = (Q.decimal d:ℂ) from Complex.conj_ofReal _]

private theorem spin_block (z : ℂ) (m : ℕ) (a : List ℤ) :
    Q.block (fun n => (spin z)^n) m a = Angular.phase ^ m * Q.block (fun n => z^n) m a := by
  induction a generalizing m with
  | nil => simp [Q.block]
  | cons d a ih =>
    simp only [Q.block,ih,pow_add,Angular.phase_eight,mul_one]
    change _ * (Angular.phase * z)^m + _ = _
    rw [mul_pow]
    ring

theorem raw_star (z : ℂ) (j : Fin 3) :
    raw (star z) j = star (State.odd 0 (raw z) j) := by
  fin_cases j <;> simp only [raw,Cert.beltrami,Q.component,star_block] <;>
    norm_num [State.odd,third,Complex.star_def,raw,Cert.beltrami,Q.component]

theorem raw_spin (z : ℂ) (j : Fin 3) :
    raw (spin z) j = Angular.phase ^ 2 * State.odd 1 (raw z) j := by
  fin_cases j <;> norm_num [raw,State.odd,Cert.beltrami,Q.component,norm_spin,spin_block,
    Angular.phase_four,Angular.phase_two,third,Complex.star_def]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]
  all_goals ring

theorem odd_flip (v : Fin 3 → ℂ) : State.odd 0 (State.odd 0 v) = v := odd_rel.ff v
theorem odd_circle (v : Fin 3 → ℂ) : State.odd 2 (State.odd 2 v) = v := odd_rel.cc v

#print axioms odd_rel
#print axioms raw_spin
#print axioms raw_star
end
end Bolza.Quasi.Surface.Rows
