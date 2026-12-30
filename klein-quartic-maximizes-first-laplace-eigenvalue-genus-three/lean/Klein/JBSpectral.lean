import JBBasis
/-! # A concrete complementary resolvent

On the tail the reciprocal multiplier has denominator greater than
two and its product with the eigenvalue is at most two. Projections
are given by the characteristic functions of the zero and first
levels, independently of how the modes are ordered. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles.Expansion
variable {c : Calculus H} {g : ℝ} (b : Expansion c g)

def pick (s : ℝ) (h : 0 ≤ s ∧ s ≤ 3) : b.Symbol where
  m i := if b.eigen i = s then 1 else 0
  val i := by split <;> norm_num
  lap i := by split <;> simp_all only [mul_one,mul_zero,abs_zero,abs_of_nonneg h.1]; linarith

def constants := b.pick 0 (by norm_num)
def main := b.pick g ⟨by linarith only [b.first.1],by linarith only [b.first.2]⟩

def resolvent : b.Symbol where
  m i := if 5.5 ≤ b.eigen i then 1/(b.eigen i-Column.ell) else 0
  val i := by
    split
    · have z : 0 < b.eigen i-Column.ell := by linarith [Column.decimal.2]
      rw [abs_of_pos (by positivity),div_le_iff₀ z]
      linarith [Column.decimal.2]
    · norm_num
  lap i := by
    split
    · have z : 0 < b.eigen i-Column.ell := by linarith [Column.decimal.2]
      have p : 0 < b.eigen i := by linarith
      rw [abs_of_pos (by positivity),← mul_div_assoc,div_le_iff₀ z]
      linarith [Column.decimal.2]
    · norm_num

theorem atLevel (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 3) (x : H) :
    b.op (b.pick a ha) x = 0 ↔ ∀ i, b.eigen i = a → b.coeff x i = 0 := by
  constructor
  · intro eq i h
    have p := b.action (b.pick a ha) x i
    rw [eq,map_zero,map_zero,Pi.zero_apply] at p
    simpa only [pick,h,if_true,one_mul] using p.symm
  · intro h
    apply b.faithful
    apply b.ext
    intro i
    rw [b.action,map_zero,map_zero,Pi.zero_apply,pick]
    dsimp only
    split
    · rw [h i (by assumption),mul_zero]
    · exact zero_mul _

theorem tail {x : H} (h : b.op b.constants x = 0) (p : b.op b.main x = 0)
    (i : ℕ) (s : b.eigen i < 5.5) : b.coeff x i = 0 := by
  rcases b.levels i with z | e | e
  · exact (b.atLevel _ _ x).mp h i z
  · exact (b.atLevel _ _ x).mp p i e
  · exact False.elim (not_le_of_lt s e)

theorem gap (x : H) (hx : c.global x) (h : b.op b.constants (c.u x) = 0)
    (p : b.op b.main (c.u x) = 0) : 5.5 * ‖c.u x‖^2 ≤ ⟪c.lap x,c.u x⟫ := by
  apply hasSum_le _ ((b.full (c.u x)).mul_left 5.5) (b.parseval _ _)
  intro i
  rw [b.diagonal x hx i,mul_assoc,← sq]
  rcases lt_or_ge (b.eigen i) 5.5 with s | s
  · rw [b.tail h p i s]; norm_num
  · exact mul_le_mul_of_nonneg_right s (sq_nonneg _)

def operators : Operators c g where
  window := b.first
  constant := b.op b.constants
  P := b.op b.main
  selfAdj := b.adjoint _
  idem x := by
    apply b.faithful
    apply b.ext
    intro i
    rw [b.action,b.action]
    simp only [main,pick]
    split <;> simp
  mean x := by
    apply (b.atLevel _ _ _).mpr
    intro i h
    rw [b.action]
    simp only [main,pick,h,if_neg (show (0:ℝ) ≠ g by linarith only [b.first.1]),zero_mul]
  first x := by
    have p := b.regular b.main x
    refine ⟨p,b.ext ?_⟩
    intro i
    rw [b.diagonal _ p,b.action,map_smul,Pi.smul_apply,smul_eq_mul,b.action]
    simp only [main,pick]
    split
    · rw [show b.eigen i = g by assumption]
    · simp
  inverse := b.op b.resolvent
  solve x h p := by
    have reg := b.regular b.resolvent x
    refine ⟨reg,(b.atLevel _ _ _).mpr ?_,(b.atLevel _ _ _).mpr ?_,b.ext ?_⟩
    · intro i e
      rw [b.action,(b.atLevel _ _ x).mp h i e,mul_zero]
    · intro i e
      rw [b.action,(b.atLevel _ _ x).mp p i e,mul_zero]
    · intro i
      rw [Calculus.shifted,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        b.diagonal _ reg,b.action,← sub_mul,← mul_assoc]
      simp only [resolvent]
      split
      · rw [mul_one_div_cancel (by linarith [Column.decimal.2] : b.eigen i-Column.ell ≠ 0),one_mul]
      · rw [b.tail h p i (by linarith),mul_zero]
  next := b.gap

#print axioms operators
end Tiles.Expansion
end
end Klein.Stability
