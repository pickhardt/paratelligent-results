import HTransport
import ADrawSleeve

/-! Construct all collar strands from their actual intersections, including
their angular lifts and the times at which they meet each parallel. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {B : Connector D c rank}

/-- The choice of widths and angular origins. A varying origin allows
a full twist of the parameterization while fixing both boundary circles. -/
structure CollarChart where
  width : ℕ → ℝ
  positive : ∀ p, 0 < width p
  zeroAt : ℕ → ℝ → ℝ
  cont : ∀ p, Continuous (zeroAt p)

namespace CollarChart
variable (R : CollarChart) (B : Connector D c rank)

def parallel (C : Cycles l) (i : ℕ) (d s : ℝ) :=
  C.proj (C.path i s) (ray d (Collar.normal (C.tangent i s)))

theorem periodic (C : Cycles l) (i : ℕ) (d : ℝ) :
    Function.Periodic (parallel C i d) (l i) := by
  intro s
  rw [parallel,C.primitive i,Darts.periodic_tangent C i]
  rfl

/-- With this convention the increasing transverse coordinate has
positive intersection with the directed cuff. -/
def height (p : ℕ) (s : ℝ) := -(B.dir p : ℝ) * R.width p * (2*s-1)
def chart (p : ℕ) (s x : ℝ) := parallel C (rank p) (R.height B p s)
  (R.zeroAt p s - (B.dir p : ℝ) * x * l (rank p))

def foot (C : Cycles l) (i j : ℕ) (d : ℝ) :=
  let z := C.cross j i
  z.2 + Collar.along (C.tangent i z.2) (C.tangent j z.1) d

def crossing (C : Cycles l) (i j : ℕ) (d : ℝ) :=
  let z := C.cross j i
  z.1 + Collar.time (C.tangent i z.2) (C.tangent j z.1) d

def unwrapped (p t : ℕ) (s : ℝ) := (B.dir p : ℝ) *
  (R.zeroAt p s - foot C (rank p) (rank t) (R.height B p s)) / l (rank p)

def timing (p t : ℕ) (s : ℝ) := crossing C (rank p) (rank t) (R.height B p s)

theorem height_continuous (p : ℕ) : Continuous (R.height B p) := by unfold height; fun_prop

theorem unwrapped_continuous (p t : ℕ) : Continuous (R.unwrapped B p t) := by
  unfold unwrapped foot
  exact (continuous_const.mul ((R.cont p).sub
    (continuous_const.add ((Collar.continuous_along _ _).comp
      (R.height_continuous B p))))).div_const _

theorem timing_continuous (p t : ℕ) : Continuous (R.timing B p t) := by
  unfold timing crossing
  exact continuous_const.add ((Collar.continuous_time _ _).comp (R.height_continuous B p))

theorem wrap (p : ℕ) (hp : p ∈ c) (s y : ℝ) :
    R.chart B p s (Int.fract ((B.dir p : ℝ) * (R.zeroAt p s - y) / l (rank p))) =
      parallel C (rank p) (R.height B p s) y := by
  let x := (B.dir p : ℝ) * (R.zeroAt p s - y) / l (rank p)
  have h : R.zeroAt p s - (B.dir p : ℝ) * Int.fract x * l (rank p) =
      y + (B.dir p * ⌊x⌋) • l (rank p) := by
    rw [zsmul_eq_mul,Int.cast_mul]
    have e : x * l (rank p) = (B.dir p : ℝ) * (R.zeroAt p s - y) :=
      div_mul_cancel₀ _ (C.positiveLength _).ne'
    rcases B.sign p hp with b|b <;> rw [b] at e ⊢ <;> norm_num at e ⊢ <;>
      rw [Int.fract] <;> linarith only [e]
  unfold chart
  rw [h]
  exact (periodic C _ _).zsmul _ _

variable (J : Frames a)
include J in
theorem onParallel {i j : ℕ} (m : C.surface.meet j i = 1) (d : ℝ) :
    C.path j (crossing C i j d) = parallel C i d (foot C i j d) := by
  obtain ⟨ne,_,_,e⟩ := C.center m
  have h := C.transverse i j ne.symm _ _ e.symm
  unfold crossing parallel foot
  dsimp only
  rw [←C.exponential,e]
  exact J.crossRay i _ _ (C.speed j _) h d

include J in
theorem actual {p t : ℕ} (hp : p ∈ c) (m : C.surface.meet (rank t) (rank p) = 1) (s : ℝ) :
    C.path (rank t) (R.timing B p t s) = R.chart B p s (Int.fract (R.unwrapped B p t s)) := by
  rw [unwrapped,R.wrap B p hp]
  exact onParallel J m _

def sleeve (m : Match C.surface g c q rank) : Sleeve C c q rank where
  chart := R.chart B
  lift := R.unwrapped B
  time := R.timing B
  cont p _ t _ _ := (R.unwrapped_continuous B p t).continuousOn
  actual p hp t ht e s _ := by
    apply R.actual B J hp
    obtain ⟨_,_,u,v,_⟩ := layoutFacts m.layout
    rw [m.meets _ (v ht) _ (u hp),e,if_pos rfl]

#print axioms actual
#print axioms sleeve
end CollarChart
end
end Klein.Pants.Weave.Paving
