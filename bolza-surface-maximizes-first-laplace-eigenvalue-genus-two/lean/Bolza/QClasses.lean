import QLinear
import QExact

/-! # Smooth cohomology in the affine coordinate

The forms have local smooth potentials in all curve germs, including
the exceptional fibers. Their coefficients in the x coordinate are
tested only where x is a local parameter. This makes all differences
supported on the exceptional fibers zero in the quotient.
-/
namespace Bolza.Geo.SmoothH1
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

def closed : Submodule ℂ TangentForm where
  carrier := {α | LocallyExact (fun _ => 1) α}
  zero_mem' := LocallyExact.zero_one
  add_mem' := fun ha hb => LocallyExact.add_one ha hb
  smul_mem' := fun c _ ha => LocallyExact.smul_one ha c

def exactForms : Submodule ℂ closed where
  carrier := {α | ∃ w : functions, ∀ p, P (abscissa p) ≠ 0 → ∀ v, α.val p v = LocalX.D p w v}
  zero_mem' := by
    refine ⟨0, fun p hp v => ?_⟩
    have h := LocalX.D_smul p hp 0 0
    simp only [zero_smul] at h
    rw [h, ContinuousLinearMap.smul_apply, smul_eq_mul, zero_mul]
    rfl
  add_mem' := by
    rintro a b ⟨w,hw⟩ ⟨u,hu⟩
    refine ⟨w+u, fun p hp v => ?_⟩
    change a.val p v + b.val p v = _
    rw [LocalX.D_add p hp, ContinuousLinearMap.add_apply, hw p hp, hu p hp]
  smul_mem' := by
    rintro c a ⟨w,hw⟩
    refine ⟨c • w, fun p hp v => ?_⟩
    change c • a.val p v = _
    rw [LocalX.D_smul p hp, ContinuousLinearMap.smul_apply, hw p hp]

abbrev Space := closed ⧸ exactForms

/-- An upper bound on the first complex Betti number of the central curve.
Finite dimensionality is explicit since finrank is zero in infinite dimension. -/
def BettiBound : Prop :=
  FiniteDimensional ℂ Space ∧ Module.finrank ℂ Space ≤ 4

def onForms (l : Cycle) : closed →ₗ[ℂ] ℂ where
  toFun α := ∫ t in Set.Ioc (0:ℝ) 1, α.val (visit l t) (deriv l.x t)
  map_add' a b := LocallyExact.addLine (α:=a.val) (β:=b.val) a.property b.property l
  map_smul' c a := LocallyExact.smulLine (α:=a.val) a.property c l

def integrate (l : Cycle) : Space →ₗ[ℂ] ℂ :=
  exactForms.liftQ (onForms l) (by
    rintro α ⟨w,hw⟩
    exact exact_period_zero (α:=α.val) w hw l)

theorem integrate_mk (l : Cycle) (α : closed) :
    integrate l (exactForms.mkQ α) =
      ∫ t in Set.Ioc (0:ℝ) 1, α.val (visit l t) (deriv l.x t) := rfl

theorem zero_iff (α : closed) :
    exactForms.mkQ α = 0 ↔ ∃ w : functions, ∀ p, P (abscissa p) ≠ 0 →
      ∀ v, α.val p v = LocalX.D p w v :=
  Submodule.Quotient.mk_eq_zero exactForms

#print axioms integrate
#print axioms zero_iff
end
end Bolza.Geo.SmoothH1
