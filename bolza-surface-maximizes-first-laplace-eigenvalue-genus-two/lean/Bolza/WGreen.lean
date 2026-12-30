import WResolvent
import WEnergy

/-! # Green equation data for the marked conformal factor

The continuous densities are fixed by the chart change. The remaining
analytic inputs identify the norms of the even and odd components with
the solutions used by the curvature estimate. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
omit [CompactSpace X] in
theorem mirror_continuous (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors)
    (i : Fin 3) : Continuous (q.orbit.mirrors.g i) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e,he,eq⟩ := c.op x
  have e0 : e 0 = x := by rw [eq,c.center]
  have ht : x ∈ e.target := e0 ▸ e.map_source he
  have inv : e.symm x = 0 := by rw [← e0]; exact e.left_inv he
  obtain ⟨f,hf,ef⟩ := c.op (q.orbit.mirrors.g i x)
  have reg : ContinuousAt (p (q.orbit.mirrors.g i x)) (b.A i x 0) := by
    rw [map_zero,← ef]
    exact f.continuousAt hf
  have hg : ContinuousAt (fun z => q.orbit.mirrors.g i (p x z)) (e.symm x) := by
    rw [inv]
    apply (reg.comp (b.A i x).continuous.continuousAt).congr
    exact (Poincare.Center.unscaled b i x).mono fun z hz => hz.symm
  apply (hg.comp (e.symm.continuousAt ht)).congr
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  change q.orbit.mirrors.g i (p x (e.symm y)) = q.orbit.mirrors.g i y
  rw [← eq,e.right_inv hy]

def inversionMap (c : Tube.Centered p) (b : MirrorGerm p q.orbit.mirrors) : C(X,X) :=
  let a := (mirror_continuous c b 1).comp (mirror_continuous c b 2)
  ⟨inversion q,a.comp (a.comp a)⟩

namespace Quadratics
open MassField
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y))
    (ht : 0 < ‖y‖) {r : X → ℂ → X}

local notation "M" => m.marking c h t form s l hl y g
local notation "D" => m.samples c h s l

def densityChange : C(X,ℝ) :=
  ⟨fun x => jac (t.eval y x) (g.u x),by
    have hc := m.norm_continuous c t form y
    have hu := g.continuous
    unfold jac
    fun_prop⟩

theorem gamma_cont :
    Continuous (Green.remainder ((M).metric ht)) := by
  unfold Green.remainder
  simp_rw [m.marking_value c h t form s l hl y g ht]
  change Continuous fun x => (1 - ‖t.eval y x‖^2) * (Real.exp (2*g.u x) - 1) - 2*g.u x
  have hc := m.norm_continuous c t form y
  have hu := g.continuous
  fun_prop

def second (R : Resolvent q) := R.apply (m.belSquare c t form y) - m.belSquare c t form y

def rest (R : Resolvent q) := m.densityChange c t form y g - 1 - m.second c t form y R

structure Curvature (R : Resolvent q) where
  sys : Green.System ‖y‖ (Real.sqrt (First.sq (M).v) / ‖y‖^2)
      (Real.sqrt (First.sq (M).w) / ‖y‖)
  even : areaInt (area ν) ((part (inversionMap c b) 1 (m.rest c t form y g R))^2) =
      (sys.rPlus*‖y‖^4)^2
  odd : areaInt (area ν) ((part (inversionMap c b) (-1) (m.second c t form y R))^2) =
      (sys.m2*‖y‖^3)^2
  full : areaInt (area ν) ((m.rest c t form y g R)^2) = (sys.r*‖y‖^3)^2
  gammaNorm : (∫ x, (Green.remainder ((M).metric ht) x)^2 ∂area ν) = (sys.G*‖y‖^4)^2

#print axioms gamma_cont
#check Curvature
#check resolvent_pair
end Quadratics
end
end Bolza.Quasi.Surface
