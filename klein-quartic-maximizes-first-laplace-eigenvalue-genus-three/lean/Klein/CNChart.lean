import CNProduct

/-! # The finite normal projection
Use finitely many slots, only some of which are occupied at each point.
The map from the two-sided rectangle records the point and its slot.
The area hypothesis is equality of measures on this incidence space.
The slot number is immaterial along extensions beyond the rectangle. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Fermi
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}

structure Chart (μ : Measure X) (ell : ℝ) where
  pos : 0 < ell
  n : ℕ
  slots : Set (X × Fin n)
  occupied : MeasurableSet slots
  dist : X × Fin n → ℝ
  meas : Measurable dist
  small : ∀ p, dist p ∈ Icc (0:ℝ) R
  label : ℝ × ℝ → X × Fin n
  area : MeasurePreserving label (cylinder ell) ((μ.prod Measure.count).restrict slots)
  over : ∀ r ∈ Ioc (0:ℝ) R, ∀ t ∈ Ioc (0:ℝ) 1, dist (label (r,t)) = r

namespace Chart
variable (a : Chart μ ell)

def read (x : X) (k : ℕ) := if h : k < a.n then a.dist (x,⟨k,h⟩) else 0

theorem slot (x : X) (i : Fin a.n) : a.read x i.val = a.dist (x,i) := by
  simp [read,i.isLt]

def cover : Cover X where
  sheets x := (active a.slots x).map ⟨Fin.val,Fin.val_injective⟩
  radius := a.read
  radial x _ h := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact (a.slot x i).symm ▸ a.small (x,i)

theorem count (x : X) : a.cover.count x ≤ (a.n : ℝ) := by
  simp only [Cover.count,cover,Finset.card_map]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin a.n)

theorem push_eq (f : ℝ → ℝ) : a.cover.push f = total a.slots (f ∘ a.dist) := by
  funext x
  simp [Cover.push,cover,Finset.sum_map,slot,total]

theorem controlled {f : ℝ → ℝ} (h : Continuous f) : Control (f ∘ a.dist) := by
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable.comp a.meas,B,fun p => b _ (a.small p)⟩

theorem push_control {f : ℝ → ℝ} (h : Continuous f) : Control (a.cover.push f) := by
  rw [a.push_eq]
  exact total_control a.occupied (a.controlled h)

theorem project [IsFiniteMeasure μ] {f : ℝ → ℝ} (h : Continuous f) :
    Integrable (a.cover.push f) μ ∧
    (∫ x, a.cover.push f x ∂μ) = 2 * ell * (∫ r in (0:ℝ)..R, f r * cosh r) := by
  refine ⟨(a.push_control h).integrable μ,?_⟩
  rw [a.push_eq,transport a.pos a.occupied a.area (a.controlled h)]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (by norm_num [R] : 0 ≤ R)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  congr 1
  unfold average
  rw [← mass (f r)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact congrArg f (a.over r hr t ht)

def lift (v : X → ℝ) (z : ℝ × ℝ) := v (a.label z).1

theorem pull {v : X → ℝ} (c : Control v) : Control (a.lift v) :=
  c.comp a.area.measurable.fst

theorem pair [IsFiniteMeasure μ] {v : X → ℝ} (c : Control v)
    {f : ℝ → ℝ} (h : Continuous f) :
    (∫ x, v x * a.cover.push f x ∂μ) =
      2 * ell * (∫ r in (0:ℝ)..R, average (a.lift v) r * (f r * cosh r)) := by
  have e : (fun x => v x * a.cover.push f x) =
      total a.slots (fun p => v p.1 * f (a.dist p)) := by
    rw [a.push_eq]
    funext x
    simp [total,Finset.mul_sum]
  rw [e]
  refine (transport a.pos a.occupied a.area ((c.comp measurable_fst).mul (a.controlled h))).trans ?_
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le (by norm_num [R] : 0 ≤ R)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [← mul_assoc]
  congr 1
  unfold average
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Function.comp_apply,lift,a.over r hr t ht]

end Chart
end Fermi
end
end Klein.Sys
