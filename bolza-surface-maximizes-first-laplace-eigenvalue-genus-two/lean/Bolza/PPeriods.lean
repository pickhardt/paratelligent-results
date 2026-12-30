import NPeriodFrame
import ExactDeRham
import ChosenBasis

/-! # From smooth period evaluation to the punctured curve

Each affine cycle is compact. To compute its period, keep the form
unchanged on that cycle and on four fixed basis cycles. The latter
force the same period vector for every choice of the excision radius.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

private theorem cycle_radius (l : Cycle) :
    ∃ R : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖l.x t‖ ≤ R :=
  isCompact_Icc.exists_bound_of_continuousOn l.x_cont

/-- A local excision on each bounded affine region suffices. The conclusion
pins down the period vector using the same four curves for all regions. -/
theorem Separate.periods_of_excision (s : Separate) (ex : DeRhamExact s.hom) (f : Diff)
    (excise : ∀ R : ℝ, ∃ α : TangentForm, LocallyExact (fun _ => 1) α ∧
      ∀ p : Point, P (abscissa p) ≠ 0 → ‖abscissa p‖ ≤ R → ∀ v : ℂ,
        α p v = v * f (abscissa p) (ordinate p)) :
    HasPeriods s.hom f (rawPeriods s.basis f) := by
  intro l
  choose r hr using fun i => cycle_radius (s.basis i)
  obtain ⟨M,hM⟩ := (Set.finite_range r).bddAbove
  obtain ⟨m,hm⟩ := cycle_radius l
  obtain ⟨α,hα,agree⟩ := excise (max m M)
  obtain ⟨z,integrate,_⟩ := ex α hα
  have eval (u : Cycle) (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖u.x t‖ ≤ max m M) :
      (∑ k, (s.hom.read Quintic.base (Quintic.base.loop u.x u.y) k : ℂ) * z k) =
        ∫ t in Set.Ioc (0:ℝ) 1, deriv u.x t * f (u.x t) (u.y t) := by
    rw [← integrate u]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have h := Set.Ioc_subset_Icc_self ht
    have bound : ‖abscissa (visit u t)‖ ≤ max m M := by
      rw [visit_x u t h]
      exact hu t h
    change α (visit u t) (deriv u.x t) = deriv u.x t * f (u.x t) (u.y t)
    rw [agree _ (visit_regular u t h) bound,visit_x u t h,visit_y u t h]
  have hz : z = rawPeriods s.basis f := by
    funext i
    have a := eval (s.basis i) fun t ht =>
      (hr i t ht).trans (le_max_of_le_right (hM (Set.mem_range_self i)))
    rw [s.basis_read i] at a
    simpa [Pi.single_apply,rawPeriods] using a
  rw [← hz]
  exact eval l fun t ht => le_max_of_le_left (hm t ht)

theorem PeriodFrame.pole_periods (a : PeriodFrame) (ex : DeRhamExact a.hom) (f : Diff)
    (excise : ∀ R : ℝ, ∃ α : TangentForm, LocallyExact (fun _ => 1) α ∧
      ∀ p : Point, P (abscissa p) ≠ 0 → ‖abscissa p‖ ≤ R → ∀ v : ℂ,
        α p v = v * f (abscissa p) (ordinate p)) :
    ∃ z, HasPeriods a.hom f z :=
  ⟨_,a.basis.separate.periods_of_excision ex f excise⟩

#print axioms Separate.periods_of_excision
#print axioms PeriodFrame.pole_periods
end
end Bolza.Geo
