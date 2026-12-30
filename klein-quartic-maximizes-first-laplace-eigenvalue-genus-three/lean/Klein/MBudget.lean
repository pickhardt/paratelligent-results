import MOrbit
import MBoostCost
import MBoostPair
import MBoostTrace

/-! Opposite displacements on a short four-cycle have total absolute
value strictly below the sum of the two cuff half-lengths. -/
namespace Klein.CuffCost
open Box Box.Spin Box.Tetra Pants Pants.Weave Pants.Weave.Development Real
open Pants.Weave.Paving.Joint.PiecesOn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6600000
set_option maxRecDepth 42000

def triple (a w b : ℝ) := mul (mul (Development.boost a) (diagonal w)) (Development.boost b)

structure AtCuff (h a b : ℝ) : Prop where
  lower : 1.96466 ≤ h
  upper : h ≤ 2.095
  left : 0 ≤ a
  right : 0 ≤ b
  incoming : Seam h a
  outgoing : Seam h b

theorem AtCuff.bound {h a b : ℝ} (H : AtCuff h a b) (w : ℝ) :
    let M := triple a w b
    ∃ r : ℝ, (∀ i j, 0 ≤ M i j) ∧
      M false false * M true true = 1 + M false true * M true false ∧
      M false true * M true false = (sinh r)^2 ∧ 1.0475 + |w| / 4 - h / 4 ≤ r := by
  intro M
  obtain ⟨p,d,u⟩ := pair H.left H.right w
  let r := arsinh (√(M false true * M true false))
  have e : M false true * M true false = (sinh r)^2 := by
    rw [show sinh r = √(M false true * M true false) from sinh_arsinh _]
    exact (sq_sqrt (show 0 ≤ M false true * M true false from mul_nonneg (p _ _) (p _ _))).symm
  refine ⟨r,p,d,e,boost H.lower H.upper H.left H.right H.incoming H.outgoing
    (arsinh_nonneg_iff.mpr (sqrt_nonneg _)) ?_⟩
  rw [←e]
  exact u

theorem budget {h k a b c d L : ℝ} (H : AtCuff h a b) (K : AtCuff k c d)
    (w x v y : ℝ) (pos : 0 ≤ L) (short : L < 4.19)
    (t : 1/2 * trace (mul (mul (mul (triple a w b) (diagonal x))
      (triple c v d)) (diagonal y)) = cosh (L/2)) :
    |w| + |v| < h + k := by
  obtain ⟨r,p,m,z,u⟩ := H.bound w
  obtain ⟨s,q,n,e,f⟩ := K.bound v
  have g := sandwich p q m n z e x y
  have lt : cosh (r+s) ≤ cosh (L/2) := by linarith only [t,g]
  have le := (le_abs_self _).trans (cosh_le_cosh.mp lt)
  rw [abs_of_nonneg (show 0 ≤ L/2 by linarith only [pos])] at le
  linarith only [le,short,u,f]

def widthAt (x : Point) (i j : ℕ) := x (cuff (Box.Tetra.edge i j))

variable {x : Point} {i : ℕ} {r : ℕ → ℤ} {L : ℝ}

theorem both (W : Walk x i r L) (win : Window x) (j : ℕ) (hj : j < count i) :
    Seam (widthAt x i j) |W.seam j| ∧ Seam (widthAt x i (j+1)) |W.seam j| := by
  let u := Box.Tetra.edge i j
  let v := Box.Tetra.edge i (j+1)
  let h := x (cuff u)
  let b := x (cuff v)
  let k := x (cuff (other u v))
  have h₀ : 1.96466 ≤ h ∧ h ≤ 2.095 := win _ (Nat.mod_lt _ (by decide : 0 < 6))
  have b₀ : 1.96466 ≤ b ∧ b ≤ 2.095 := win _ (Nat.mod_lt _ (by decide : 0 < 6))
  have k₀ : 1.96466 ≤ k := (win _ (Nat.mod_lt _ (by decide : 0 < 6))).1
  have p : 0 < sinh h * sinh b := mul_pos (sinh_pos_iff.mpr (by linarith only [h₀.1]))
    (sinh_pos_iff.mpr (by linarith only [b₀.1]))
  have e : cosh |W.seam j| = (cosh h * cosh b + cosh k)/(sinh h * sinh b) := by
    rw [cosh_abs]
    exact (eq_div_iff p.ne').mpr (W.hex j hj)
  refine ⟨⟨b,k,b₀.1,b₀.2,k₀,e⟩,⟨h,k,h₀.1,h₀.2,k₀,?_⟩⟩
  rw [e,mul_comm (cosh h),mul_comm (sinh h)]
  rfl

theorem cycle (A B : Mat) : trace (mul A B) = trace (mul B A) := by unfold trace mul; ring

#print axioms budget
end
end Klein.CuffCost
