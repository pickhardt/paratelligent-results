import KMobiusLiftCore
import IChartProjection
import GCentered

/-! # Transport of holomorphic disk coordinates

A Möbius map of branch sets takes ordinary fibers to ordinary fibers.
There the target abscissa is a fractional linear function of the source
abscissa with nonzero denominator. Removal across the exceptional fibers
gives holomorphic disk expressions on the compactification.
-/
namespace Bolza.Geo.Mobius
open Filter Topology Set Quasi.Surface Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000

variable {P Q : Quintic} {p : P.Curve → ℂ → P.Curve}

theorem finite_value {y : P.Curve} (hy : y ≠ none) :
    abscissa P y = some (P.xCoord y) := by
  cases y with
  | none => exact (hy rfl).elim
  | some z => rfl

private theorem finite_near (c : Tube.Centered p) {x : P.Curve} (hx : x ≠ none) :
    ∀ᶠ z in 𝓝 (0:ℂ), p x z ≠ none := by
  obtain ⟨v,hv,e⟩ := c.op x
  have t : ContinuousAt (p x) 0 := e ▸ v.continuousAt hv
  exact t.eventually (isOpen_ne.mem_nhds (by simpa only [c.center] using hx))

theorem pushed (m : Mobius) (h : m.act '' P.branch = Q.branch)
    (e : P.Curve ≃ₜ Q.Curve) (lift : ∀ y, abscissa Q (e y) = m.act (abscissa P y))
    (c : Tube.Centered p) (a : Forward P p) : Forward Q (transported e.symm p) := by
  apply OrdinaryProjection.forward (transported_centered e.symm p c)
  intro y hy nr
  let x := e.symm y
  have ex : e x = y := e.apply_symm_apply y
  have regular : abscissa P x ∉ P.branch := by
    intro k
    have t := mem_image_of_mem m.act k
    rw [h,← lift,ex,finite_value hy,Q.finite_branch] at t
    exact nr t
  have hx : x ≠ none := by
    rintro eq
    rw [eq] at regular
    exact regular P.infinity_branch
  have n : P.f (P.xCoord x) ≠ 0 := by
    rwa [finite_value hx,P.finite_branch] at regular
  let f := fun z => P.xCoord (p x z)
  have df : DifferentiableAt ℂ f 0 := ((ordinary_iff_forward c).2 a) x hx n
  have nz : m.c * f 0 + m.d ≠ 0 := by
    have b := lift x
    rw [ex,finite_value hy,finite_value hx,act,project] at b
    simp only [f,c.center]
    intro k
    rw [if_pos k] at b
    contradiction
  have d := ((df.const_mul m.a).add_const m.b).div ((df.const_mul m.c).add_const m.d) nz
  apply d.congr_of_eventuallyEq
  have cont := ((df.const_mul m.c).add_const m.d).continuousAt
  filter_upwards [finite_near c hx,cont.eventually_ne nz] with z hz hz'
  have b := lift (p x z)
  rw [finite_value hz,act,project,if_neg hz'] at b
  change Q.xCoord (e (p x z)) = _
  cases k : e (p x z) with
  | none => rw [k,abscissa] at b; contradiction
  | some w =>
    rw [k,abscissa] at b
    exact Option.some.inj b

#print axioms pushed
end
end Bolza.Geo.Mobius
