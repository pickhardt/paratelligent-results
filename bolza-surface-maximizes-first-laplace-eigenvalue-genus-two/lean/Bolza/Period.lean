import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverting the Bolza period map by contraction
There are two Banach iterations. For fixed h solve the equation for each
holomorphic column. Then solve the finite dimensional graph equation for h.
The Hodge identities, the trace estimate and Torelli interpretation remain
geometric inputs. No continuity, topological degree or covering assumptions
are needed.
-/
namespace Bolza
noncomputable section
set_option maxHeartbeats 3000000

def graphTarget : ℝ := 0.004187^2 + 0.005685^2 + 0.006122^2 + 0.004158^2

variable {H U V Y : Type}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- H is the harmonic parameter space, Y the symmetric period graphs,
U and V the spaces of square-integrable forms of the two types.
M is multiplication by the Beltrami coefficient. -/
structure PeriodCore (H U V Y : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  M : H →ₗ[ℝ] U →ₗ[ℝ] V
  T : V →ₗ[ℝ] U
  P : V →ₗ[ℝ] V
  eta : Fin 2 → U
  col : Fin 2 → Y →ₗ[ℝ] V
  L : H →ₗ[ℝ] Y
  F : H → Y
  disk : ∀ h u, 4*3.1415*(0.41 - 0.41^2 + 0.41^3/3)*‖M h u‖^2 ≤ ‖h‖^2*‖u‖^2
  boundT : ∀ v, ‖T v‖ ≤ ‖v‖
  boundP : ∀ v, ‖P v‖ ≤ ‖v‖
  unit : ∀ i, ‖eta i‖ = 1
  frob : ∀ y, ‖y‖^2 = ‖col 0 y‖^2 + ‖col 1 y‖^2
  lin : ∀ h i, col i (L h) = P (M h (eta i))
  graph : ∀ h, ‖h‖ ≤ 0.033 → ∀ i x, x = eta i + T (M h x) → col i (F h) = P (M h x)
  trace : ℝ
  traceBound : 1 ≤ 3.1416*trace
  scalar : ∀ h, trace*‖h‖^2 = 3*‖L h‖^2
  dim : Module.finrank ℝ H = Module.finrank ℝ Y

namespace PeriodCore
variable (p : PeriodCore H U V Y)

theorem mult (h : H) (u : U) : ‖p.M h u‖ ≤ 0.55*‖h‖*‖u‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
  nlinarith only [p.disk h u,sq_nonneg (‖h‖*‖u‖)]

theorem small {h : H} (hh : ‖h‖ ≤ 0.033) (u : U) : ‖p.M h u‖ ≤ 0.01815*‖u‖ := by
  linarith only [p.mult h u,mul_le_mul_of_nonneg_right hh (norm_nonneg u)]

theorem split (h k : H) (x y : U) :
    ‖p.M h x - p.M k y‖ ≤ ‖p.M h (x-y)‖ + ‖p.M (h-k) y‖ := by
  have e : p.M h x - p.M k y = p.M h (x-y) + p.M (h-k) y := by
    rw [map_sub,map_sub,LinearMap.sub_apply,sub_add_sub_cancel]
  rw [e]
  exact norm_add_le _ _

variable [CompleteSpace U]

theorem solution {h : H} (hh : ‖h‖ ≤ 0.033) (i : Fin 2) :
    ∃ x, x = p.eta i + p.T (p.M h x) := by
  let f : U → U := fun x => p.eta i + p.T (p.M h x)
  have a : ContractingWith ⟨(0.01815 : ℝ), by norm_num⟩ f := by
    refine ⟨show (0.01815:ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
    exact (p.boundT _).trans (p.small hh _)
  exact ⟨_,a.fixedPoint_isFixedPt.eq.symm⟩

omit [CompleteSpace U] in
theorem correction {h : H} (hh : ‖h‖ ≤ 0.033) {i : Fin 2} {x : U}
    (e : x = p.eta i + p.T (p.M h x)) :
    ‖x‖ ≤ 1.019 ∧ ‖x - p.eta i‖ ≤ 0.01850 := by
  have a := (p.boundT _).trans (p.small hh x)
  have b := norm_add_le (p.eta i) (p.T (p.M h x))
  rw [← e,p.unit] at b
  have c : x - p.eta i = p.T (p.M h x) := sub_eq_of_eq_add' e
  rw [c]
  constructor <;> linarith only [a,b]

omit [CompleteSpace U] in
theorem change {h k : H} (hh : ‖h‖ ≤ 0.033) (hk : ‖k‖ ≤ 0.033)
    {i : Fin 2} {x y : U} (e : x = p.eta i + p.T (p.M h x))
    (d : y = p.eta i + p.T (p.M k y)) :
    ‖x - y‖ ≤ 0.572*‖h-k‖ := by
  have eq : x - y = p.T (p.M h x - p.M k y) := by
    rw [map_sub, ← sub_eq_of_eq_add' e, ← sub_eq_of_eq_add' d,sub_sub_sub_cancel_right]
  have a : ‖x-y‖ ≤ ‖p.M h x - p.M k y‖ := by rw [eq]; exact p.boundT _
  linarith only [a,p.split h k x y,p.small hh (x-y),p.mult (h-k) y,
    mul_le_mul_of_nonneg_left (p.correction hk d).1 (norm_nonneg (h-k)),norm_nonneg (h-k)]

def R (h : H) : Y := p.F h - p.L h

omit [CompleteSpace U] in
theorem remainderColumn {h : H} (hh : ‖h‖ ≤ 0.033) {i : Fin 2} {x : U}
    (e : x = p.eta i + p.T (p.M h x)) :
    p.col i (p.R h) = p.P (p.M h (x - p.eta i)) := by
  rw [R,map_sub,p.graph h hh i x e,p.lin,map_sub,map_sub]

theorem remainder {h : H} (hh : ‖h‖ ≤ 0.033) : ‖p.R h‖ ≤ 0.00048 := by
  have band (i : Fin 2) : ‖p.col i (p.R h)‖^2 ≤ (0.000336:ℝ)^2 := by
    obtain ⟨x,e⟩ := p.solution hh i
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [p.remainderColumn hh e]
    have a := (p.boundP _).trans (p.small hh (x-p.eta i))
    linarith only [a,(p.correction hh e).2]
  nlinarith only [p.frob (p.R h),band 0,band 1,sq_nonneg (‖p.R h‖-0.00048)]

theorem lipschitz {h k : H} (hh : ‖h‖ ≤ 0.033) (hk : ‖k‖ ≤ 0.033) :
    ‖p.R h - p.R k‖ ≤ 0.030*‖h-k‖ := by
  have band (i : Fin 2) : ‖p.col i (p.R h - p.R k)‖^2 ≤ (0.0207*‖h-k‖)^2 := by
    obtain ⟨x,e⟩ := p.solution hh i
    obtain ⟨y,d⟩ := p.solution hk i
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [map_sub,p.remainderColumn hh e,p.remainderColumn hk d,← map_sub]
    have a := (p.boundP _).trans (p.split h k (x-p.eta i) (y-p.eta i))
    rw [sub_sub_sub_cancel_right] at a
    linarith only [a,p.small hh (x-y),p.change hh hk e d,p.mult (h-k) (y-p.eta i),
      mul_le_mul_of_nonneg_left (p.correction hk d).2 (norm_nonneg (h-k)),norm_nonneg (h-k)]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm_nonneg _))
  nlinarith only [p.frob (p.R h - p.R k),band 0,band 1,sq_nonneg ‖h-k‖]

omit [CompleteSpace U] in
theorem lower (h : H) : ‖h‖ ≤ 3.07 * ‖p.L h‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm_nonneg _))
  nlinarith only [p.scalar h,mul_le_mul_of_nonneg_right p.traceBound (sq_nonneg ‖h‖),
    sq_nonneg ‖p.L h‖]

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y] [CompleteSpace H]

/-- The affine correction contracts by at most 0.1 on the closed ball.
Its fixed point lies strictly inside, and injectivity holds on the whole ball. -/
theorem invert {Z : Y} (target : ‖Z‖^2 ≤ graphTarget) :
    ∃ h : H, ‖h‖ < 0.033 ∧ p.F h = Z := by
  have inj : Function.Injective p.L := by
    intro h k e
    have a := p.lower (h-k)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at a
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm a (norm_nonneg _)))
  let E := LinearMap.linearEquivOfInjective p.L inj p.dim
  have rev (y : Y) : ‖E.symm y‖ ≤ 3.07*‖y‖ := by
    have e : p.L (E.symm y) = y := E.apply_symm_apply y
    simpa only [e] using p.lower (E.symm y)
  let f : H → H := fun h => E.symm (Z - p.R h)
  have inside (h : H) (hh : ‖h‖ ≤ 0.033) : ‖f h‖ < 0.033 := by
    have z : ‖Z‖ ≤ 0.01023 := by
      unfold graphTarget at target
      nlinarith only [target,sq_nonneg (‖Z‖-0.01023)]
    exact lt_of_le_of_lt (rev _) (by linarith only [z,p.remainder hh,norm_sub_le Z (p.R h)])
  let B := Metric.closedBall (0:H) 0.033
  have ball (h : H) : h ∈ B ↔ ‖h‖ ≤ 0.033 := by simp [B,Metric.mem_closedBall]
  have maps : Set.MapsTo f B B := fun h hh => (ball (f h)).mpr (inside h ((ball h).mp hh)).le
  have c : ContractingWith ⟨(0.1 : ℝ),by norm_num⟩ (maps.restrict f B B) := by
    refine ⟨show (0.1:ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro h k
    change dist (f h.val) (f k.val) ≤ (0.1:ℝ)*dist h.val k.val
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [← map_sub,sub_sub_sub_cancel_left]
    apply (rev _).trans
    rw [norm_sub_rev]
    linarith only [p.lipschitz ((ball h.val).mp h.property) ((ball k.val).mp k.property),
      norm_nonneg (h.val-k.val)]
  have complete : IsComplete B := Metric.isClosed_closedBall.isComplete
  have zero : (0:H) ∈ B := (ball _).mpr (by norm_num)
  obtain ⟨h,hh,e,_⟩ := ContractingWith.exists_fixedPoint' complete maps c zero (edist_ne_top _ _)
  have id : f h = h := e
  refine ⟨h,by simpa only [id] using inside h ((ball _).mp hh),?_⟩
  have key : p.L h = Z - (p.F h - p.L h) := by
    calc
      p.L h = E (f h) := by rw [id]; rfl
      _ = _ := E.apply_symm_apply _
  rw [eq_sub_iff_add_eq,add_comm,sub_add_cancel] at key
  exact key

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y] [CompleteSpace H] in
theorem unique {h k : H} (hh : ‖h‖ ≤ 0.033) (hk : ‖k‖ ≤ 0.033) (e : p.F h = p.F k) :
    h = k := by
  have a := p.lower (h-k)
  have b := p.lipschitz hh hk
  unfold R at b
  rw [e,sub_sub_sub_cancel_left,norm_sub_rev] at b
  rw [map_sub] at a
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith only [a,b,norm_nonneg (h-k)]

end PeriodCore

/-- The remaining inputs identify the Hilbert-space model with the geometric
period map, and interpret equality with Z by Torelli on the marked surfaces. -/
structure PeriodData (rep : ℝ → Prop) where
  H : Type
  U : Type
  V : Type
  Y : Type
  [hg : NormedAddCommGroup H]
  [hs : NormedSpace ℝ H]
  [ug : NormedAddCommGroup U]
  [us : NormedSpace ℝ U]
  [vg : NormedAddCommGroup V]
  [vs : NormedSpace ℝ V]
  [yg : NormedAddCommGroup Y]
  [ys : NormedSpace ℝ Y]
  [hc : CompleteSpace H]
  [uc : CompleteSpace U]
  [hd : FiniteDimensional ℝ H]
  [yd : FiniteDimensional ℝ Y]
  core : PeriodCore H U V Y
  Z : Y
  target : ‖Z‖^2 ≤ graphTarget
  tore : ∀ h, ‖h‖ < 0.033 → core.F h = Z → rep ‖h‖

theorem PeriodData.cover {rep : ℝ → Prop} (p : PeriodData rep) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 0.033 ∧ rep t := by
  letI := p.hg
  letI := p.hs
  letI := p.ug
  letI := p.us
  letI := p.vg
  letI := p.vs
  letI := p.yg
  letI := p.ys
  letI := p.hc
  letI := p.uc
  letI := p.hd
  letI := p.yd
  obtain ⟨h,hh,e⟩ := p.core.invert p.target
  exact ⟨‖h‖,norm_nonneg _,hh,p.tore h hh e⟩

#print axioms PeriodCore.invert
#print axioms PeriodCore.unique
#print axioms PeriodData.cover
end
end Bolza
