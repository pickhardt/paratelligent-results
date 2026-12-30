import Period
import Mathlib.Analysis.Complex.Basic

/-!
A Hodge decomposition on (0,1)-forms. The potential is chosen independently
for each input. Its derivatives and its harmonic remainder are uniquely
determined and linear, even if the potential is only defined up to constants.
Here W denotes the potentials, U and V the two spaces of forms and K the
harmonic subspace of V. The pairing is the normalized wedge integral.
-/
namespace Bolza
noncomputable section
set_option maxHeartbeats 1500000

structure PeriodHodge (H U V Y W : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W] where
  M : H →ₗ[ℝ] U →ₗ[ℝ] V
  eta : Fin 2 → U
  unit : ∀ i, ‖eta i‖ = 1
  del : W →ₗ[ℝ] U
  bar : W →ₗ[ℝ] V
  K : Submodule ℝ V
  split : ∀ v : V, ∃ w : W, v - bar w ∈ K
  orth : ∀ (w : W) (v : V), v ∈ K → ‖bar w + v‖^2 = ‖bar w‖^2 + ‖v‖^2
  equal : ∀ w, ‖del w‖ = ‖bar w‖
  cup : U →ₗ[ℝ] V →ₗ[ℝ] ℂ
  hol : ∀ i w, cup (eta i) (bar w) = 0
  anti : ∀ w v, v ∈ K → cup (del w) v = 0
  stokes : ∀ w z, cup (del w) (bar z) = cup (del z) (bar w)
  commute : ∀ h x y, cup x (M h y) = cup y (M h x)
  col : Fin 2 → Y →ₗ[ℝ] V
  frob : ∀ y, ‖y‖^2 = ‖col 0 y‖^2 + ‖col 1 y‖^2
  pack : (Fin 2 → V) →ₗ[ℝ] Y
  coords : ∀ v : Fin 2 → V, (∀ i, v i ∈ K) →
    (∀ i j, cup (eta i) (v j) = cup (eta j) (v i)) → ∀ i, col i (pack v) = v i

namespace PeriodHodge
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]
    (d : PeriodHodge H U V Y W)

/-- A representative of the equivalence class of potentials. -/
def potential (v : V) : W := (d.split v).choose

def harmonic (v : V) : V := v - d.bar (d.potential v)

theorem mem (v : V) : d.harmonic v ∈ d.K := (d.split v).choose_spec

theorem decompose (v : V) : d.bar (d.potential v) + d.harmonic v = v :=
  add_sub_cancel _ _

/-- Splitting uniqueness in both derivative components. -/
theorem unique {v : V} {w : W} {a : V} (ha : a ∈ d.K) (hv : d.bar w + a = v) :
    d.del (d.potential v) = d.del w ∧ d.harmonic v = a := by
  have h0 : d.bar (d.potential v - w) + (d.harmonic v - a) = 0 := by
    rw [map_sub,sub_add_sub_comm,d.decompose,hv,sub_self]
  have h := d.orth (d.potential v - w) _ (d.K.sub_mem (d.mem v) ha)
  rw [h0,norm_zero] at h
  constructor
  · apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, d.equal]
    nlinarith only [h,sq_nonneg ‖d.harmonic v - a‖]
  · apply sub_eq_zero.mp
    rw [← norm_eq_zero]
    nlinarith only [h,sq_nonneg ‖d.bar (d.potential v - w)‖]

theorem add (v u : V) :
    d.del (d.potential (v+u)) = d.del (d.potential v) + d.del (d.potential u) ∧
    d.harmonic (v+u) = d.harmonic v + d.harmonic u := by
  rw [← map_add]
  apply d.unique (d.K.add_mem (d.mem v) (d.mem u))
  rw [map_add,add_add_add_comm,d.decompose,d.decompose]

theorem smul (r : ℝ) (v : V) :
    d.del (d.potential (r • v)) = r • d.del (d.potential v) ∧
    d.harmonic (r • v) = r • d.harmonic v := by
  rw [← map_smul]
  apply d.unique (d.K.smul_mem r (d.mem v))
  rw [map_smul,← smul_add,d.decompose]

def T : V →ₗ[ℝ] U where
  toFun v := d.del (d.potential v)
  map_add' v u := (d.add v u).1
  map_smul' r v := (d.smul r v).1

def P : V →ₗ[ℝ] V where
  toFun := d.harmonic
  map_add' v u := (d.add v u).2
  map_smul' r v := (d.smul r v).2

theorem energy (v : V) : ‖d.T v‖^2 + ‖d.P v‖^2 = ‖v‖^2 := by
  change ‖d.del (d.potential v)‖^2 + ‖d.harmonic v‖^2 = _
  rw [d.equal,← d.orth _ _ (d.mem v),d.decompose]

theorem boundT (v : V) : ‖d.T v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (d.energy v)

theorem boundP (v : V) : ‖d.P v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (d.energy v)

theorem onHarmonic {v : V} (hv : v ∈ d.K) : d.T v = 0 ∧ d.P v = v := by
  simpa only [map_zero] using d.unique (v := v) (w := 0) hv (by rw [map_zero,zero_add])

#print axioms T
#print axioms P
#print axioms energy
end PeriodHodge
end
end Bolza
