import HTLift
import HTComparison

namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable {X : Type} {lam a b c : ℝ} {W : Primitive.Weak lam X}

/-- The form used on the cut surfaces is also used on tube sums. -/
structure Area (W : Primitive.Weak lam X) where
  measurable : MeasurableSpace X
  μ : Measure X
  finite : IsFiniteMeasure μ
  area : μ.real Set.univ = 8*π
  integrate : ∀ f, W.integral f = ∫ x, f x ∂μ
  center : ∀ f, W.domain f → ∀ t : ℝ, W.domain (fun x => f x-t) ∧
    W.energy (fun x => f x-t) = W.energy f
  positive : ∀ f, W.domain f → 0 ≤ W.energy f



theorem Area.rayleigh (A : Area W) (f : X → ℝ) (hf : W.domain f)
    (i : Integrable f A.μ) (j : Integrable (fun x => (f x)^2) A.μ) :
    lam * ((∫ x, (f x)^2 ∂A.μ) - (∫ x, f x ∂A.μ)^2/(8*π)) ≤ W.energy f := by
  letI := A.measurable
  letI := A.finite
  let M := ∫ x, f x ∂A.μ
  let t := M/(8*π)
  obtain ⟨d,e⟩ := A.center f hf t
  have v : W.integral (fun x => f x - t) = 0 := by
    rw [A.integrate,integral_sub i (integrable_const t),integral_const,smul_eq_mul,A.area]
    change M-8*π*t = 0
    unfold t
    field_simp
  have h := W.gap _ d v
  rw [e,A.integrate] at h
  have id (x : X) : (f x - t)^2 = (f x)^2-2*t*f x+t^2 := by ring
  simp_rw [id] at h
  rw [integral_add (j.sub' (i.const_mul _)) (integrable_const _),
    integral_sub j (i.const_mul _),integral_const_mul,integral_const,smul_eq_mul,A.area] at h
  convert h using 2
  unfold t M
  field_simp
  ring

/-- Piecewise C² profiles in X = sinh(distance), with a continuous
first derivative at every seam and matching C¹ extension by zero. -/
structure Smooth (f d b : Field) : Prop where
  jet : ∀ i ∈ range 15, ∀ x, HasDerivAt (f i) (d i x) x ∧ HasDerivAt (d i) (b i x) x
  second : regular b
  join : ∀ i ∈ range 14, f i 1 = f (i+1) 0 ∧ d i 1 = d (i+1) 0
  ends : d 0 0 = 0 ∧ f 14 1 = 0 ∧ d 14 1 = 0

def radial (f d b : Field) : Field := fun i s =>
  f i s + ((36+((i:ℝ)+s)^2)*b i s + 2*(i+s)*d i s)/G

def accel : Field := fun i _ => 2*((F i).c : ℝ)/10^7

theorem smooth : Smooth profile slope accel := by
  refine ⟨fun i _ s => jet i s,fun _ _ => continuous_const,
    fun i hi => joined (mem_range.mpr ((mem_range.mp hi).trans (by decide))),ends.1,?_,?_⟩
  · exact (joined (i:=14) (by decide)).1.trans ends.2.1
  · exact (joined (i:=14) (by decide)).2.trans ends.2.2

theorem ident : radial profile slope accel = response :=
  funext fun i => funext fun s => (equation i s).symm
#print axioms Area.rayleigh
end
end Klein.Spline
