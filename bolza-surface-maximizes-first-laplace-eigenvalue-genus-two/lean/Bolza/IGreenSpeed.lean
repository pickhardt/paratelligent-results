import IGreenParameter

/-! # Intrinsic velocity in the period coordinates

Differentiate the regular coordinate selected at the evaluation point.
At infinity this is y/x³. Near infinity it is x, since every nearby
finite point is off the branch locus. This is precisely the velocity
convention of the two chart formulas.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing Set
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

def localParam (x : Point) : Point → ℂ :=
  if x = none then fun y => ordinate y / abscissa y ^ 3
  else if ordinate x = 0 then ordinate else abscissa

def speed (p : ℂ → Point) (z : ℂ) := deriv (localParam (p z) ∘ p) z

variable {p : ℂ → Point} {u v : ℂ → ℂ} {z : ℂ}

theorem front_speed (h : v z ^ 2 = P (u z))
    (e : p z = basePoint (base.aff (u z,v z)))
    (k : ∀ᶠ w in 𝓝 z, v w^2 = P (u w) ∧ p w = basePoint (base.aff (u w,v w))) :
    speed p z = if v z = 0 then deriv v z else deriv u z := by
  have x : abscissa ∘ p =ᶠ[𝓝 z] u := by
    filter_upwards [k] with w hw
    rw [Function.comp_apply,hw.2,basePoint_aff _ hw.1]
    rfl
  have y : ordinate ∘ p =ᶠ[𝓝 z] v := by
    filter_upwards [k] with w hw
    rw [Function.comp_apply,hw.2,basePoint_aff _ hw.1]
    rfl
  rw [speed,localParam,e,basePoint_aff _ h,if_neg (Option.some_ne_none _)]
  change deriv ((if v z = 0 then ordinate else abscissa) ∘ p) z = _
  split
  · exact y.deriv_eq
  · exact x.deriv_eq

theorem front (a : AnalyticAt ℂ u z) (b : AnalyticAt ℂ v z)
    (k : ∀ᶠ w in 𝓝 z, v w^2 = P (u w) ∧ p w = basePoint (base.aff (u w,v w))) :
    Front p (speed p) z := by
  refine ⟨u,v,a,b,?_⟩
  filter_upwards [k,k.eventually_nhds] with w hw j
  exact ⟨hw.1,hw.2,front_speed hw.1 hw.2 j⟩

theorem reciprocal_values {a b : ℂ} (h : b^2 = base.rev a) :
    let x := basePoint (base.inf (a,b))
    abscissa x = a⁻¹ ∧ ordinate x = b / a^3 ∧ ordinate x / abscissa x ^ 3 = b := by
  by_cases n : a = 0
  · have m : b = 0 := by simpa [n,Quintic.rev] using h
    simp [Quintic.inf,n,m,basePoint_none,abscissa,ordinate]
  · rw [Quintic.inf,if_neg (show (a,b).1 ≠ 0 from n),basePoint_aff _ (Forward.reciprocal n h)]
    refine ⟨rfl,rfl,?_⟩
    change b / a^3 / (a⁻¹)^3 = b
    field_simp

theorem back_speed (h : v z ^ 2 = base.rev (u z))
    (e : p z = basePoint (base.inf (u z,v z)))
    (k : ∀ᶠ w in 𝓝 z, v w^2 = base.rev (u w) ∧ p w = basePoint (base.inf (u w,v w)))
    (reg : u z ≠ 0 → v z ≠ 0) :
    speed p z = if u z = 0 then deriv v z else deriv (fun s => (u s)⁻¹) z := by
  rw [speed,localParam]
  by_cases o : u z = 0
  · have n : p z = none := by rw [e,Quintic.inf,if_pos o,basePoint_none]
    rw [if_pos n,if_pos o]
    apply EventuallyEq.deriv_eq
    filter_upwards [k] with w hw
    rw [Function.comp_apply,hw.2]
    exact (reciprocal_values hw.1).2.2
  · have a : ordinate (p z) ≠ 0 := by
      rw [e,(reciprocal_values h).2.1]
      exact div_ne_zero (reg o) (pow_ne_zero _ o)
    have n : p z ≠ none := fun r => a (by rw [r]; rfl)
    rw [if_neg n,if_neg a,if_neg o]
    apply EventuallyEq.deriv_eq
    filter_upwards [k] with w hw
    rw [Function.comp_apply,hw.2]
    exact (reciprocal_values hw.1).1

theorem back (a : AnalyticAt ℂ u z) (b : AnalyticAt ℂ v z) (o : u z = 0)
    (k : ∀ᶠ w in 𝓝 z, v w^2 = base.rev (u w) ∧ p w = basePoint (base.inf (u w,v w))) :
    Back p (speed p) z := by
  obtain ⟨U,s,j⟩ := local_injective (base.analytic_rev 0) (by rw [base.rev_deriv]; exact one_ne_zero)
  have m : ∀ᶠ w in 𝓝 z, u w ∈ U := a.continuousAt (by rwa [o])
  refine ⟨u,v,a,b,o,?_⟩
  filter_upwards [k,k.eventually_nhds,m] with w hw i l
  refine ⟨hw.1,hw.2,back_speed hw.1 hw.2 i ?_⟩
  intro hn V
  exact hn (j l (mem_of_mem_nhds s) (by rw [← hw.1,V];simp [Quintic.rev]))

#print axioms front
#print axioms back
end
end Bolza.Geo.SharedDisk
