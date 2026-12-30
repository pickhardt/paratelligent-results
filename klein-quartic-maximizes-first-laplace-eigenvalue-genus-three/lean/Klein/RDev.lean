import RDevDef
import RMobDisk

/-! Pulling back an immersed uniformizing map by a disk motion.
For a negative chart both the source and target are conjugated. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

namespace Uniformizer
open Filter _root_.Metric
variable (u : Uniformizer)

theorem jet_of_inside (z : ℂ) (h : ‖z‖ < 1) :
    Tangent (u.F z) (velocity u.F z) := by
  have s (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) : ‖t‖ < 1 := by simpa [mem_ball] using ht
  exact lift_tangent isOpen_ball u.hol (fun t ht => (u.valid t (s t ht)).1)
    (fun t ht => (u.valid t (s t ht)).2) (fun t ht => u.immersion t (s t ht))
    z (by simpa [mem_ball] using h)

private theorem reverse_deriv {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj a) z := by
  have c : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_conj.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  have l := (Complex.continuous_conj.continuousAt (x := a)).tendsto.comp
    (h.tendsto_slope_zero.comp c)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa [Function.comp_def,smul_eq_mul] using l


private theorem orient_deriv (e : Bool) {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a (direct e z)) :
    HasDerivAt (fun w => direct e (f (direct e w))) (direct e a) z := by
  cases e
  · exact reverse_deriv (f:=f) h
  · exact h

private theorem unit_oriented (e : Bool) {z : ℂ} (hz : ‖z‖ < 1) : ‖direct e z‖ < 1 := by
  cases e <;> simp [direct_value,hz]

theorem chart_deriv (f : Motion) (e : Bool) {z a : ℂ}
    (hz : ‖z‖ < 1) (g : HasDerivAt f.atZ a (direct e z)) (i : Fin 3) :
    HasDerivAt (fun w => u.chart f e w i)
      (direct e a * direct e (velocity u.F (f.atZ (direct e z)) i)) z := by
  have m : f.atZ (direct e z) ∈ ball (0:ℂ) 1 := by
    simpa [mem_ball] using f.maps (unit_oriented e hz)
  have t : HasDerivAt (fun w => u.F w i) (velocity u.F (f.atZ (direct e z)) i)
      (f.atZ (direct e z)) :=
    ((u.hol i).differentiableAt (isOpen_ball.mem_nhds m)).hasDerivAt
  rw [mul_comm,←direct_mul]
  exact orient_deriv e (t.comp _ g)

theorem chart_velocity (f : Motion) (e : Bool) {z a : ℂ}
    (hz : ‖z‖ < 1) (g : HasDerivAt f.atZ a (direct e z)) :
    velocity (u.chart f e) z = direct e a • orientTriple e (velocity u.F (f.atZ (direct e z))) :=
  funext (fun i => (u.chart_deriv f e hz g i).deriv)

theorem chart_hol (f : Motion) (e : Bool) (i : Fin 3) :
    DifferentiableOn ℂ (fun z => u.chart f e z i) (ball 0 1) := by
  intro z hz
  have m : ‖z‖ < 1 := by simpa [mem_ball] using hz
  exact (u.chart_deriv f e m (f.jac (unit_oriented e m)) i).differentiableAt.differentiableWithinAt

theorem chart_valid (f : Motion) (e : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    Cone (u.chart f e z) := by
  have h := turned (u.jet_of_inside _ (f.maps (unit_oriented e hz))) e
  exact ⟨h.ne,h.curve⟩

theorem chart_regular (f : Motion) (e : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    regular (u.chart f e z) (velocity (u.chart f e) z) := by
  obtain ⟨a,n,g⟩ := f.derivative (unit_oriented e hz)
  obtain ⟨w,hw⟩ := (turned (u.jet_of_inside _ (f.maps (unit_oriented e hz))) e).immersion
  have n' : direct e a ≠ 0 := (map_ne_zero_iff _ (direct e).injective).mpr n
  refine ⟨w,?_⟩
  rw [u.chart_velocity f e hz g]
  have v (p q : Triple) (r : ℂ) : wedge p (r • q) w = r * wedge p q w := by
    simpa only [one_smul,one_mul,zero_smul,add_zero,one_pow] using wedge_scale 1 r 0 p q w
  rw [v]
  exact mul_ne_zero n' hw

theorem chart_zero (f : Motion) (e : Bool) :
    u.chart f e 0 = orientTriple e (u.F f.origin) := by rw [chart,map_zero,f.zero]

private theorem continuous_direct {S : Type} [TopologicalSpace S] {e : S → Bool} {v : S → ℂ}
    (he : Continuous e) (hv : Continuous v) : Continuous (fun x => direct (e x) (v x)) := by
  have c : Continuous (fun o : Bool =>
      (direct o).toContinuousLinearEquiv.toContinuousLinearMap) := continuous_of_discreteTopology
  exact (c.comp he).clm_apply hv

theorem chart_point {S : Type} [TopologicalSpace S] (f : S → Motion) (e : S → Bool)
    (ho : Continuous (fun x => (f x).origin)) (he : Continuous e) (i : Fin 3) :
    Continuous (fun x => u.chart (f x) (e x) 0 i) := by
  simp_rw [chart_zero]
  exact continuous_direct he ((u.hol i).continuousOn.comp_continuous ho
    (fun x => by simpa [mem_ball] using (f x).inside))

theorem chart_tangent {S : Type} [TopologicalSpace S] (f : S → Motion) (e : S → Bool)
    (ho : Continuous (fun x => (f x).origin)) (ht : Continuous (fun x => (f x).phase))
    (he : Continuous e) (i : Fin 3) : Continuous (fun x => velocity (u.chart (f x) (e x)) 0 i) := by
  let a (x : S) := (f x).phase * (1-(‖(f x).origin‖^2:ℝ))
  have ha : Continuous a :=
    ht.mul (continuous_const.sub (Complex.continuous_ofReal.comp (ho.norm.pow 2)))
  have g (x : S) : velocity (u.chart (f x) (e x)) 0 i =
      direct (e x) (a x) * direct (e x) (velocity u.F (f x).origin i) := by
    have d : HasDerivAt (f x).atZ (a x) (direct (e x) 0) := by
      rw [map_zero]; exact (f x).center_deriv
    have c := u.chart_deriv (f x) (e x) (by simp) d i
    rw [map_zero,Motion.zero] at c
    exact c.deriv
  simp_rw [g]
  exact (continuous_direct he ha).mul (continuous_direct he
    ((velocity_holo isOpen_ball u.hol i).continuousOn.comp_continuous ho
      (fun x => by simpa [mem_ball] using (f x).inside)))

#print axioms chart_hol
#print axioms chart_regular
#print axioms chart_valid
#print axioms chart_tangent
end Uniformizer
end
end Klein.Stability.Tiles.Triangulation
