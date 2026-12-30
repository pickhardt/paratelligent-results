import GNormBridge
import GTestSurface
import GTensorInversion
import GTensorSplit

/-! # The curvature certificate on a marked disk model

All components use one weak inverse on the area of the center. The
quadratic term, the remainder and the inversion averages therefore
refer to precisely the fields entering the mass comparison.
-/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Deformation Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y)) (ph : m.phase = Poincare.Center.square c)

local notation "M" => m.marking c h t form s l hl y g
local notation "D" => gradientGraph (area ν) p
local notation "L" => ContinuousMap.toLp 2 (area ν) ℝ
local notation "E" => m.belSquare c t form y

include c h form in
private theorem bound_square (x : X) (hT : ‖y‖ ≤ 0.04) :
    ‖t.eval y x‖^2 ≤ 0.287*0.04^2 := by
  calc
    _ ≤ (0.535*(0.04:ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) ((m.eval_cap c h t form y x).trans
      (mul_le_mul_of_nonneg_left hT (by norm_num))) 2
    _ ≤ _ := by norm_num

theorem gamma_field (ht : 0 < ‖y‖) :
    Green.remainder ((M).metric ht) =
      ⇑(m.densityChange c t form y g - 1 - (2:ℝ) • (⟨g.u,g.continuous⟩ : C(X,ℝ)) + E) := by
  ext x
  rw [Green.remainder,m.marking_value c h t form s l hl y g ht]
  change (1-‖t.eval y x‖^2)*(Real.exp (2*g.u x)-1)-2*g.u x =
    (1-‖t.eval y x‖^2)*Real.exp (2*g.u x)-1-2*g.u x+‖t.eval y x‖^2
  ring

variable (ht : 0 < ‖y‖) (hT : ‖y‖ ≤ 0.04) {r : X → ℂ → X}
    (ch : Change p r (t.eval y) g.u) (hu : C2 p g.u) (R : Resolvent q)

include ph hT ch hu in
theorem of_integral
    (res : L (R.apply E) = (2:ℝ) • ((D).solve (L E,0)).1)
    (law : ∀ f, C2 p f →
      (∫ x, jac (t.eval y x) (g.u x) * ⟪grad r g.u x,grad r f x⟫_ℝ ∂area ν) =
        ∫ x, (1-jac (t.eval y x) (g.u x)) * f x ∂area ν) :
    Nonempty (m.Curvature c h t form s l hl y g ht R) := by
  let u : C(X,ℝ) := ⟨g.u,g.continuous⟩
  let mass := m.densityChange c t form y g
  have hu₀ (x : X) : 0 ≤ u x := by
    have a : Real.exp 0 ≤ Real.exp (2 * u x) := by
      rw [Real.exp_zero]
      exact (((M).metric ht).exp_bounds x).1
    linarith only [Real.exp_le_exp.mp a]
  obtain ⟨du,rep,mem⟩ := chart_gradient h (u:=u) hu
  have test := chart_test (u:=u) (m:=mass) ch hu (fun _ => rfl) ht hT
    (m.eval_cap c h t form y) (t.finite y).aestronglyMeasurable du rep law
  have anis := m.tensor_bounds c h t form s l hl y g ph ht hT du
  have split : ‖L (MassField.part (inversionMap c b) (-1) E)‖ ≤
      2*0.535*(Real.sqrt (First.sq (M).v) / ‖y‖^2)*(Real.sqrt (First.sq (M).w) / ‖y‖)*‖y‖^3 := by
    refine (m.odd_cap c h t form s l hl y g ph).trans (le_of_eq ?_)
    field_simp
    exact Or.inl (by ring)
  obtain ⟨sys,even,odd,full,gamma⟩ := Green.norm_bridge (area ν) D (inversionMap c b)
    (inversion_mp q) (Tensor.pull (inversion q) (inversion_mp q)) _ (fun _ => rfl)
    (inversion_graph c h b) u E mass (R.apply E) du _ ht hT hu₀
    (fun x => m.bound_square c h t form y x hT) (fun _ => rfl)
    (m.e_cap c h t form y) split res mem test anis
  refine ⟨sys,even,odd,full,?_⟩
  rw [m.gamma_field c h t form s l hl y g ht]
  exact gamma

#print axioms gamma_field
#print axioms of_integral
end
end Bolza.Quasi.Surface.Quadratics
