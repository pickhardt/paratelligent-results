import IChartRegular
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Re-expressing a curve germ in the covering coordinate

The ordinary parameter is the abscissa. At a simple root, the ordinate
is the parameter, since the polynomial is locally one-to-one there.
Both choices give smooth lifts of real-smooth curve germs.
-/
namespace Bolza.Crossing.Parameter
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {Y : Type} {p : ℂ → Y} {L : ℂ × ℂ → Y}
    {u v U V P : ℂ → ℂ} {S : Set ℂ}

theorem smooth_lift (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S) (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (e : ∀ᶠ w in 𝓝 (0:ℂ), v w ^ 2 = P (u w))
    (m : ∀ᶠ w in 𝓝 (0:ℂ), p w = L (u w,v w))
    (d : P (u 0) = 0 → deriv P (u 0) ≠ 0) (an : AnalyticAt ℂ P (u 0))
    (a : ContDiffAt ℝ 3 U 0) (b : ContDiffAt ℝ 3 V 0)
    (au : U 0 = u 0) (bv : V 0 = v 0)
    (eq : ∀ᶠ w in 𝓝 (0:ℂ), V w ^ 2 = P (U w)) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ContDiffAt ℝ 3 F 0 ∧
      ∀ᶠ w in 𝓝 (0:ℂ), p (F w) = L (U w,V w) := by
  have hU := a
  have hV := b
  have E := eq
  by_cases q : v 0 = 0
  · have ne := d (by rw [← e.self_of_nhds, q]; norm_num)
    have st : HasStrictDerivAt P (deriv P (u 0)) (u 0) := an.hasStrictFDerivAt.hasStrictDerivAt
    have iso := st.hasStrictFDerivAt_equiv ne
    let g := iso.toPartialHomeomorph P
    have B : g.source ∈ 𝓝 (u 0) := g.open_source.mem_nhds iso.mem_toPartialHomeomorph_source
    have I : InjOn P g.source := g.injOn
    let T := {w | w ∈ S ∧ u w ∈ g.source ∧ v w^2 = P (u w) ∧ p w = L (u w,v w)}
    have mem : T ∈ 𝓝 (0:ℂ) := inter_mem h (inter_mem (hu.continuousAt B) (inter_mem e m))
    have one : InjOn v T := by
      rintro x ⟨a,b,c,f⟩ y ⟨a',b',c',f'⟩ eq
      have E' : u x = u y := I b b' (by rw [← c,← c',eq])
      apply inj a a'
      rw [f,f',E',eq]
    obtain ⟨W,j,o,_,r⟩ := inverse hv mem one
    have tend : Tendsto V (𝓝 0) (𝓝 (v 0)) := bv ▸ hV.continuousAt.tendsto
    have hol : ContDiffAt ℝ 3 (W ∘ V) 0 := (show AnalyticAt ℂ W (V 0) by rwa [bv]).contDiffAt.restrict_scalars ℝ |>.comp 0 hV
    have zero : (W ∘ V) 0 = 0 := by rw [Function.comp_apply,bv,o]
    have val : Tendsto (W ∘ V) (𝓝 0) (𝓝 0) := by simpa only [zero] using hol.continuousAt.tendsto
    refine ⟨W ∘ V,zero,hol,?_⟩
    have uB : ∀ᶠ w in 𝓝 (0:ℂ), U w ∈ g.source := hU.continuousAt (by rwa [au])
    filter_upwards [tend.eventually r,val.eventually m,val.eventually e,
      val.eventually (show ∀ᶠ w in 𝓝 (0:ℂ), u w ∈ g.source from hu.continuousAt B),
      E,uB] with w a b c x y z
    have vEq : v ((W ∘ V) w) = V w := a
    have uEq : u ((W ∘ V) w) = U w := I x z (by rw [← c,← y,vEq])
    rw [b,uEq,vEq]
  · obtain ⟨Z,y,j,o,_,k,Y,g,r⟩ := ordinary h inj hu hv e m rfl rfl q
    have lim : Tendsto U (𝓝 0) (𝓝 (u 0)) := au ▸ hU.continuousAt.tendsto
    have hol : ContDiffAt ℝ 3 (Z ∘ U) 0 := (show AnalyticAt ℂ Z (U 0) by rwa [au]).contDiffAt.restrict_scalars ℝ |>.comp 0 hU
    have zero : (Z ∘ U) 0 = 0 := by rw [Function.comp_apply,au,o]
    refine ⟨Z ∘ U,zero,hol,?_⟩
    have nz : (y ∘ U) 0 + V 0 ≠ 0 := by rw [Function.comp_apply,au,Y,bv,← two_mul]; exact mul_ne_zero two_ne_zero q
    have c : ContinuousAt (y ∘ U) 0 := (show AnalyticAt ℂ y (U 0) by rwa [au]).continuousAt.comp hU.continuousAt
    filter_upwards [lim.eventually r,lim.eventually g,E,(c.add hV.continuousAt).eventually_ne nz]
      with w l a b n
    have eq : y (U w) = V w := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (y (U w) + V w)*(y (U w)-V w) = 0 by rw [← sq_sub_sq,a,b,sub_self])).resolve_left n)
    rw [Function.comp_apply,l,eq]

#print axioms smooth_lift
end
end Bolza.Crossing.Parameter
