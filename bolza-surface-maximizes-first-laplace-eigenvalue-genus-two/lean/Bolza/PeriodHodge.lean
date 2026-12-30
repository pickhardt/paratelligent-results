import PeriodHodgeSplit

/-!
The graph columns are determined by the Hodge equations. Their symmetry
follows from Stokes applied to the exact corrections. No graph value or
identity for the nonlinear period map is required as an input.
-/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 2000000
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]
    (d : PeriodHodge H U V Y W)

def Disk : Prop :=
  ∀ h u, 4*3.1415*(0.41 - 0.41^2 + 0.41^3/3)*‖d.M h u‖^2 ≤ ‖h‖^2*‖u‖^2

/-- The harmonic coordinates of the first-order columns. -/
def L : H →ₗ[ℝ] Y where
  toFun h := d.pack (fun i => d.P (d.M h (d.eta i)))
  map_add' h k := by
    rw [← map_add]
    congr 1
    funext i
    simp only [map_add,LinearMap.add_apply,Pi.add_apply]
  map_smul' r h := by
    change _ = r • d.pack _
    rw [← map_smul]
    congr 1
    funext i
    simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply]

theorem coordinate (i : Fin 2) (v : V) :
    d.cup (d.eta i) (d.P v) = d.cup (d.eta i) v := by
  change d.cup _ (v - d.bar _) = _
  rw [map_sub,d.hol,sub_zero]

theorem lin (h : H) (i : Fin 2) : d.col i (d.L h) = d.P (d.M h (d.eta i)) := by
  apply d.coords (fun j => d.P (d.M h (d.eta j))) (fun _ => d.mem _)
  intro a b
  rw [d.coordinate,d.coordinate,d.commute]

/-- Isolate the contribution of the exact correction to the pairing. -/
theorem correctionCup (i : Fin 2) (v w : V) :
    d.cup (d.eta i + d.T v) w =
      d.cup (d.eta i) (d.P w) + d.cup (d.del (d.potential v)) (d.bar (d.potential w)) := by
  rw [map_add, LinearMap.add_apply,d.coordinate]
  congr 1
  have hv := d.anti (d.potential v) _ (d.mem w)
  unfold harmonic at hv
  rw [map_sub,sub_eq_zero] at hv
  exact hv

theorem symmetric {h : H} {x : Fin 2 → U}
    (e : ∀ i, x i = d.eta i + d.T (d.M h (x i))) (i j : Fin 2) :
    d.cup (d.eta i) (d.P (d.M h (x j))) = d.cup (d.eta j) (d.P (d.M h (x i))) := by
  have a := d.correctionCup i (d.M h (x i)) (d.M h (x j))
  have b := d.correctionCup j (d.M h (x j)) (d.M h (x i))
  rw [← e i,d.commute] at a
  rw [← e j] at b
  rw [d.stokes] at a
  exact add_right_cancel (a.symm.trans b)

/-- Choice only provides a total function off the small ball. On the ball
the fixed point exists and is unique. -/
def alpha (h : H) (i : Fin 2) : U :=
  Classical.epsilon (fun x => x = d.eta i + d.T (d.M h x))

def F (h : H) : Y := d.pack (fun i => d.P (d.M h (d.alpha h i)))

theorem contraction (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033) (i : Fin 2) :
    ContractingWith ⟨(0.01815 : ℝ), by norm_num⟩
      (fun x => d.eta i + d.T (d.M h x)) := by
  refine ⟨show (0.01815:ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,← map_sub]
  refine (d.boundT _).trans ?_
  have m : ‖d.M h (x-y)‖ ≤ 0.55*‖h‖*‖x-y‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
    nlinarith only [disk h (x-y),sq_nonneg (‖h‖*‖x-y‖)]
  change _ ≤ (0.01815:ℝ) * ‖x-y‖
  linarith only [m,mul_le_mul_of_nonneg_right hh (norm_nonneg (x-y))]

variable [CompleteSpace U]

theorem equation (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033) (i : Fin 2) :
    d.alpha h i = d.eta i + d.T (d.M h (d.alpha h i)) := by
  have a := d.contraction disk hh i
  exact Classical.epsilon_spec (p := fun x => x = d.eta i + d.T (d.M h x))
    ⟨a.fixedPoint,a.fixedPoint_isFixedPt.eq.symm⟩

theorem alpha_eq (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033)
    (i : Fin 2) (x : U) (e : x = d.eta i + d.T (d.M h x)) :
    d.alpha h i = x := by
  have a := d.contraction disk hh i
  exact a.fixedPoint_unique' (d.equation disk hh i).symm e.symm

theorem graph (disk : d.Disk) (h : H) (hh : ‖h‖ ≤ 0.033)
    (i : Fin 2) (x : U) (e : x = d.eta i + d.T (d.M h x)) :
    d.col i (d.F h) = d.P (d.M h x) := by
  rw [← d.alpha_eq disk hh i x e]
  exact d.coords _ (fun _ => d.mem _) (d.symmetric (d.equation disk hh)) i

def core (disk : d.Disk) (trace : ℝ) (traceBound : 1 ≤ 3.1416*trace)
    (scalar : ∀ h, trace*‖h‖^2 = 3*‖d.L h‖^2)
    (dim : Module.finrank ℝ H = Module.finrank ℝ Y) : PeriodCore H U V Y where
  M := d.M
  T := d.T
  P := d.P
  eta := d.eta
  col := d.col
  L := d.L
  F := d.F
  disk := disk
  boundT := d.boundT
  boundP := d.boundP
  unit := d.unit
  frob := d.frob
  lin := d.lin
  graph := d.graph disk
  trace := trace
  traceBound := traceBound
  scalar := scalar
  dim := dim

#print axioms lin
#print axioms symmetric
#print axioms graph
#print axioms core
end
end Bolza.PeriodHodge
