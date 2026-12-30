import MirrorMathVector
import GluingChart

/-! Concrete patch data for each of the three families. The component
axes allow independent orthogonal changes of frame. Transport from
a geometric chart must give these coordinates and these derivatives. -/
namespace Bolza.Gluing
open Radial
noncomputable section
set_option maxHeartbeats 1700000

structure Axes (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  axis : Channel → V
  short : ∀ i, ‖axis i‖ ≤ 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Axes.combine (e : Axes V) (f : ℕ → ℤ → ℕ → ℝ → ℝ) (L : List Channel)
    (z : ℂ) : V :=
  (L.map fun i => channel f i.1 i.2 z • e.axis i).sum

theorem Axes.error (e : Axes V) (l : ℤ) (L : List Channel) (z : ℂ) :
    ‖e.combine (residual l) L z‖ ≤ envelope l L z := by
  induction L with
  | nil => simp [combine,envelope]
  | cons a L ih =>
    simp only [combine,envelope,List.map_cons,List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (e.short a)

/-- The two neighboring charts are reflected across the corresponding
mirrors. At a missing neighbor one can choose zero axes. The central
chart, the frames and their geometric compatibility are separate data. -/
structure Assembly (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  c : Radial.Chart
  j : Jet
  grad : ‖j.u‖ + ‖j.v‖ ≤ rawG c.q + rawG c.r
  lap : |j.l| + |j.m| ≤ rawL c.q + rawL c.r
  centerAxes : Axes V
  leftAxes : Axes V
  rightAxes : Axes V
  q : Bolza.Mirror.Transition V
  r : Bolza.Mirror.Transition V

def loss (t : Family) : ℝ := (Bolza.Mirror.valueUnits t : ℝ)/10^12
def slope (t : Family) : ℝ := (Bolza.Mirror.slopeUnits t : ℝ)/10^12

def Assembly.patch (s : Assembly V) (t : Family) : Patch V t (loss t) (slope t) where
  c := s.c
  j := s.j
  grad := s.grad
  lap := s.lap
  base := s.centerAxes.combine (expansion t.idx) t.entries s.c.p
  dq := s.q.d t
  dr := s.r.d t
  eq₀ := (s.q.costs t).1
  er₀ := (s.r.costs t).1
  gq := s.q.g t
  gr := s.r.g t
  eq₁ := (s.q.costs t).2
  er₁ := (s.r.costs t).2
  p₀ := s.centerAxes.combine (residual t.idx) t.entries s.c.p
  q₀ := s.leftAxes.combine (residual t.idx) t.entries s.c.q
  r₀ := s.rightAxes.combine (residual t.idx) t.entries s.c.r
  hp := s.centerAxes.error _ _ _
  hq := s.leftAxes.error _ _ _
  hr := s.rightAxes.error _ _ _

theorem Assembly.value (s : Assembly V) (t : Family) :
    ‖(s.patch t).base‖ ≤ ‖(s.patch t).glued‖ + |loss t| :=
  (s.patch t).value

theorem Assembly.residual (s : Assembly V) (t : Family) :
    4*Real.pi*‖(s.patch t).residual‖^2 ≤
      4*3.1416*(glueError (loss t) (slope t))^2 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (s.patch t).bound 2)
    (show 0 ≤ 4*Real.pi by positivity)).trans (s.c.estimate_sq t _ _)

#print axioms Assembly.value
#print axioms Assembly.residual
end
end Bolza.Gluing
