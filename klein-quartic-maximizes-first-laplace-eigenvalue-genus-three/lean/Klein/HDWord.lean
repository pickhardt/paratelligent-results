import HDBounds
import GDTrace

/-! # Unrestricted integer lifts of the seven perpendicular words

The half-turn at a cuff is an integer before the common multitwist
is known. The regular triangle trace calculation below uses the same
transfer matrix as at the unknown surface. -/
namespace Klein.Pants
open Box Box.Spin Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000

def halfTurn (x : Point) (i j : ℕ) (r : ℕ → ℤ) : ℝ :=
  x (twist (edge i j)) + (r j:ℝ)*x (cuff (edge i j))

def step (C w : ℝ) : Mat := fun u v =>
  exp (orientation u / 2 * w) * sqrt ((C + orientation u * orientation v)/2)

def block (x : Point) (i : ℕ) (r : ℕ → ℤ) (j : ℕ) :=
  step (seamCosine i j x) (halfTurn x i j r)

def raw (x : Point) (i : ℕ) (r : ℕ → ℤ) :=
  let A := block x i r
  let B := mul (mul (A 0) (A 1)) (A 2)
  1/2 * trace (if i < 12 then B else mul B (A 3))

def code (i j : ℕ) : ℤ := if i < 12 then key (i%3) j else 0

def Allowed (i : ℕ) (r : ℕ → ℤ) : Prop :=
  ∀ j < count i, if i < 12 then Odd (r j) else Even (r j)

theorem code_allowed (i : ℕ) : Allowed i (code i) := by
  intro j _
  unfold code key
  split
  · split
    · exact ⟨0,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  · exact ⟨0,by norm_num⟩

theorem standard (x : Point) (i : Fin 15) :
    raw x i.val (code i.val) = halfTrace i x := by
  have h (j : ℕ) : block x i.val (code i.val) j = transfer i.val j x := by
    have q : ((code i.val j):ℝ) = shift i.val j := by simp [code,key,shift]
    unfold block halfTurn transfer winding step
    rw [q]
  unfold raw halfTrace
  simp only [h]

/-- A triangle window with any fixed lift. -/
private theorem triple (d v w z : ℝ) :
    1/2 * trace (mul (mul (step (seam d) v) (step (seam d) w)) (step (seam d) z)) =
      sumTrace d v w z := by
  have e (p q r : ℝ) : cosh ((p+q+r)/2) =
      (exp (p/2)*exp (q/2)*exp (r/2) + exp (-p/2)*exp (-q/2)*exp (-r/2))/2 := by
    rw [cosh_eq,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 3 <;> ring
  rw [sumTrace,show v-w+z = v + (-w) + z by ring,show v+w-z = v+w+(-z) by ring,e,e,e,e]
  simp only [trace,mul,step,orientation,Bool.false_eq_true,if_false,if_true,neg_mul,mul_neg,
    mul_one,one_mul,neg_neg,neg_div,div_mul_eq_mul_div,← sub_eq_add_neg,diag,offDiag]
  ring

variable {L : ℝ} {x : Point}

theorem cuff_value (ref : Reference L x) (p : ℕ) : x (cuff p) = L/2 := by
  rw [ref.coordinates,if_pos (show (cuff p).val < 6 from Nat.mod_lt p (by decide))]

theorem twist_value (ref : Reference L x) (p : ℕ) : x (twist p) = L/8 := by
  rw [ref.coordinates,if_neg (show ¬(twist p).val < 6 by unfold twist; simp)]

theorem regular_seam (ref : Reference L x) (i j : ℕ) :
    seamCosine i j x = seam (L/8) := by
  unfold seamCosine seam
  simp only [cuff_value ref,show 4*(L/8)=L/2 by ring]
  have a : cosh (L/2) - 1 ≠ 0 := by
    apply (sub_pos.mpr _).ne'
    rw [← cosh_zero,cosh_lt_cosh,abs_zero]
    exact abs_pos.mpr (by linarith only [ref.bounds.1])
  have b : sinh (L/2) ≠ 0 := (sinh_pos_iff.mpr (by linarith only [ref.bounds.1])).ne'
  field_simp
  linarith only [congrArg (fun u => u*cosh (L/2)) (cosh_sq_sub_sinh_sq (L/2))]

theorem regular_triangle (ref : Reference L x) {i : ℕ} (hi : i < 12)
    (r : ℕ → ℤ) :
    raw x i r = sumTrace (L/8) (displacement (L/8) (r 0))
      (displacement (L/8) (r 1)) (displacement (L/8) (r 2)) := by
  have e (j : ℕ) : block x i r j = step (seam (L/8)) (displacement (L/8) (r j)) := by
    rw [block,regular_seam ref,halfTurn,cuff_value ref,twist_value ref,displacement]
    ring
  unfold raw
  simp only [if_pos hi,e]
  exact triple _ _ _ _

theorem recover_key (ref : Reference L x) {i : ℕ} (hi : i < 12)
    {r : ℕ → ℤ} (ok : Allowed i r) (small : raw x i r = cosh (L/2)) :
    ∃ k : Fin 3, ∀ j < 3, r j = key k.val j := by
  rw [regular_triangle ref hi,show L/2=4*(L/8) by ring] at small
  have scale : Scale (L/8) := ⟨ref.bounds.1,ref.bounds.2⟩
  exact scale.one r (by simpa only [Allowed,count,if_pos hi] using ok) small

#print axioms recover_key
end
end Klein.Pants
