import RegCast
import TwentyTrials

/-! # Componentwise identification on the base triangle -/
namespace Bolza.Cert
open Quasi.Mirrors Quasi.Surface Radial
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 50000

private theorem join2 {a b x y : ℝ} (i : a = x) (j : b = y) :
    ![a,b] = ![x,y] := by rw [i,j]

private theorem join3 {a b c x y z : ℝ} (i : a = x) (j : b = y) (k : c = z) :
    ![a,b,c] = ![x,y,z] := by rw [i,j,k]

private theorem join4 {a b c d x y z w : ℝ} (i : a = x) (j : b = y) (k : c = z) (m : d = w) :
    ![a,b,c,d] = ![x,y,z,w] := by rw [i,j,k,m]

private theorem t_eq (z : ℂ) :
    ![channel (expansion lT) none T1 z,channel (expansion lT) (some 2) T1 z,
      channel (expansion lT) none T3 z] = bareT z := by
  funext i
  fin_cases i <;> rfl

private theorem u_eq (z : ℂ) :
    ![channel (expansion lU) none U01 z,channel (expansion lU) (some 1) U01 z,
      channel (expansion lU) none U23 z,channel (expansion lU) (some 3) U23 z] = bareU z := by
  funext i
  fin_cases i <;> rfl

private theorem e_eq (z : ℂ) :
    ![channel (expansion lE) none E1 z,channel (expansion lE) none E2 z] = bareE z := by
  funext i
  fin_cases i <;> rfl


private theorem combine (check : ℕ → ℤ → Option ℕ → Block → Bool)
    (eq : ∀ i l r p, check i l r p = true → ∀ x y, Cub.Trace.reg x y i =
      channel (expansion l) r p (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))))
    (h : (check 10033 lT none T1 && check 10244 lT (some 2) T1 && check 10836 lT none T3 &&
      check 12837 lU none U01 && check 12838 lU (some 1) U01 &&
      check 13363 lU none U23 && check 13364 lU (some 3) U23 &&
      check 11469 lE none E1 && check 12009 lE none E2) = true) :
    Layout.ProgramIdentities := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨t0,t1⟩,t2⟩,u0⟩,u1⟩,u2⟩,u3⟩,e0⟩,e1⟩ := h
  constructor
  · intro z _
    exact (join3 (eq _ _ _ _ t0 z.1 z.2) (eq _ _ _ _ t1 z.1 z.2)
      (eq _ _ _ _ t2 z.1 z.2)).trans (t_eq _)
  · intro z _
    exact (join4 (eq _ _ _ _ u0 z.1 z.2) (eq _ _ _ _ u1 z.1 z.2)
      (eq _ _ _ _ u2 z.1 z.2) (eq _ _ _ _ u3 z.1 z.2)).trans (u_eq _)
  · intro z _
    exact (join2 (eq _ _ _ _ e0 z.1 z.2) (eq _ _ _ _ e1 z.1 z.2)).trans (e_eq _)

theorem agreement (h : verify = true) : Layout.ProgramIdentities :=
  combine testAt (fun _ _ _ _ => component) h
#print axioms agreement
end Bolza.Cert
