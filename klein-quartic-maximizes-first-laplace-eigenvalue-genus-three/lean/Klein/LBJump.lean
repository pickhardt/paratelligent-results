import LBGlue
import LBAction
import JBEdge

/-! # Observations on neighboring triangles

Evaluate the physical value and Euclidean normal derivative. The
two local inward normals point in opposite directions. Before the
metric contraction, the jump is a difference of values or a sum
of normal derivatives. -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def sample (s : Wall) (b : Bool) (y : ℝ) : Vec :=
  if b then (WithLp.equiv 2 _).symm (fun i : Fin 8 =>
      _root_.deriv (fun t => F (along (pt s y) (dir s y) t) i) 0)
  else F (pt s y)

theorem sample_eq (s : Wall) (b : Bool) (y : ℝ) : sample s b y = row s b y := by
  cases b
  · exact (value s y).symm
  · ext j
    exact (normal s y j).deriv

def turnBack (b : Bool) (v : Vec) : Vec := if b then -v else v

def jump (n : Face) (s : Wall) (b : Bool) (y : ℝ) : Vec :=
  let v := sample s b y
  carrier n v - turnBack b (carrier (reflect false s n) v)

def localR (s : Wall) (b : Bool) (y : ℝ) : Vec :=
  turnBack b (U (side s) (wall s) (row s b y))

def L (s : Wall) (b : Bool) (y : ℝ) (i : ℕ) :=
  (Trial.trace s ((side s).perm i).1 b).field b y
def R (s : Wall) (b : Bool) (y : ℝ) (i : ℕ) :=
  -(Trial.signedPhase b ((side s).perm i).2) * (Trial.trace s i b).field b y

theorem right_eq (s : Wall) (b : Bool) (y : ℝ) (i : Fin 8) :
    localR s b y (perm _ (wall s) i) = R s b y i := by
  cases b <;> simp only [localR,turnBack,if_true,Bool.false_eq_true,if_false,
    PiLp.neg_apply,move,R,Trial.signedPhase,neg_neg,neg_mul] <;> rfl

theorem radial_eq (s : Wall) (hs : s ≠ 2) (b : Bool) (y : ℝ) (i : ℕ) (hi : i < 8) :
    L s b y i = R s b y i := by
  have h : localR s b y = row s b y := by
    rw [localR,glue _ hs]
    cases b <;> simp [turnBack]
  exact (congrArg (fun v : Vec => v (perm _ (wall s) ⟨i,hi⟩)) h.symm).trans
    (right_eq _ _ _ _)

theorem jump_sq (n : Face) (s : Wall) (b : Bool) (y : ℝ) :
    ‖jump n s b y‖^2 = ∑ i ∈ range 8, ‖L s b y i - R s b y i‖^2 := by
  have h : jump n s b y = carrier n (row s b y - localR s b y) := by
    simp only [jump,sample_eq,right,localR,turnBack,map_sub]
    split <;> simp
  rw [h,LinearIsometryEquiv.norm_map,PiLp.norm_sq_eq_of_L2,
    ← Equiv.sum_comp (perm _ (wall s)),← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [PiLp.sub_apply,right_eq]
  rfl

#print axioms jump_sq
#print axioms radial_eq

end
end Klein.Stability.Tiles.Atlas

