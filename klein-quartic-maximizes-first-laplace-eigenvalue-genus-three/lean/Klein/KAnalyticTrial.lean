import KAnalyticEdges
import KAnalyticModels
import ColumnTransport

/-! The edge fields at the fixed geometric parameters. The order of modes,
banks and conjugacy class elements agrees with the finite array computation.
The analytic estimates hold before identifying the 120 coefficients of
these explicit functions with the output of the arithmetic interpreter. -/
namespace Klein.Column.Trial
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def vector (reflected : Bool) (k i : ℕ) : ℂ :=
  let (n,inf) := modes[i]?.getD (0,false)
  if inf == (k == 7) then
    if inf then 1 else parameters 6 ^ ((n * (if reflected then 7-k else k)) % 7)
  else 0

theorem vector_norm (r : Bool) (k i : ℕ) : ‖vector r k i‖ ≤ 1 := by
  simp only [vector]
  split
  · split
    · simp
    · rw [norm_pow,parameters,norm_geoPhase,one_pow]
  · simp

def trace (s k : ℕ) (normal : Bool) : EdgeTrace :=
  EdgeTrace.ofPhases (Slice.mirror s normal) (vector false k) (vector true k)
    (fun i _ => vector_norm false k i) (fun i _ => vector_norm true k i)

def conjugateTrace (t : EdgeTrace) : EdgeTrace where
  path := t.path.flip
  a := fun i => conj (t.a i)
  b := fun i => conj (t.b i)
  ha := fun i hi => by rw [Complex.norm_conj]; exact t.ha i hi
  hb := fun i hi => by rw [Complex.norm_conj]; exact t.hb i hi

def signedPhase (positive : Bool) (n : ℕ) : ℂ :=
  if positive then parameters 5 ^ n else -(parameters 5 ^ n)

theorem signedPhase_norm (p : Bool) (n : ℕ) : ‖signedPhase p n‖ = 1 := by
  unfold signedPhase
  split <;> simp only [norm_neg,norm_pow,parameters,norm_geoPhase,one_pow]

def jumpFields (normal : Bool) (i : ℕ) : JumpFields where
  source := trace 2 ((side 2).perm i).1 normal
  reflected := trace 2 i normal
  phase := signedPhase normal ((side 2).perm i).2
  phaseBound := (signedPhase_norm _ _).le

def banks : List (ℕ × G) :=
  (List.range 3).flatMap fun s => (transporters s).map fun g => (s,g)

theorem counts : banks.length = 36 ∧ class8.length = 42 := by native_decide

def inverseIndex (g : G) (i : ℕ) : ℕ :=
  ((List.range 8).find? fun k => (g.perm k).1 == i).getD 0

def actions := (banks.map Prod.snd) ++ class8

theorem checkedActions : (actions.all fun g =>
    (List.range 8).all fun i => decide (
      inverseIndex g i < 8 ∧ (g.perm (inverseIndex g i)).1 = i ∧
      (g.perm i).1 < 8 ∧ inverseIndex g (g.perm i).1 = i)) = true := by
  native_decide

theorem validAction (g : G) (hg : g ∈ actions) (i : ℕ) (hi : i < 8) :
    inverseIndex g i < 8 ∧ (g.perm (inverseIndex g i)).1 = i ∧
      (g.perm i).1 < 8 ∧ inverseIndex g (g.perm i).1 = i :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checkedActions g hg) i
    (List.mem_range.mpr hi))

def backward (g : G) (i j : ℕ) : ℕ × ℕ × ℕ :=
  let k := inverseIndex g i
  let l := inverseIndex g j
  (k,l,((g.perm k).2+3-(g.perm l).2)%3)

def stress (s i j exponent : ℕ) (positive : Bool) : StressFields where
  tangent := trace s i false
  normal := trace s i true
  tangentBar := conjugateTrace (trace s j false)
  normalBar := conjugateTrace (trace s j true)
  speed := signedPhase positive exponent * Slice.speed s
  speedBound := by rw [norm_mul,signedPhase_norm,one_mul]; exact Slice.speed_bound s

def stressFields (i j b u : ℕ) : StressFields :=
  let (s,g) := banks[b]?.getD (0, default)
  let (i',j',a) := if u = 0 then (i,j,0) else backward (class8[u-1]?.getD default) i j
  let (k,l,c) := backward g i' j'
  stress s k l (a+c) g.sign

def jumpModel {c : Bool → ℕ → ℕ → ℂ}
    (h : ∀ b i, i < 8 → ∀ k < 120, diskCoeff ((jumpFields b i).value b) k = c b i k) :
    JumpModel c := JumpModel.fromFields jumpFields h

def classModel {m : Bool → CMat}
    (h : ∀ p i, i < 8 → ∀ j < 8,
      m p i j = classSum p (fun b g => quadrature (stressFields i j b g).value)) :
    ClassModel m := ClassModel.fromFields stressFields h

#print axioms jumpModel
#print axioms classModel
#print axioms counts
#print axioms validAction
end
end Klein.Column.Trial
