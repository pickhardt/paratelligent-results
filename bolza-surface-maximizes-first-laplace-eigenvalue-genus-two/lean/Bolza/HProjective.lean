import HReadJet
import EighteenBranchMobius

/-! # Comparing two local inverses across the sheets

Two local branches with nonzero value either agree near the point
or become equal after sheet exchange. In either case their centered
disk parameters differ by a rotation. -/
namespace Bolza.Projective.Fractional
open Metric Filter Topology Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

def reverse (g : Fractional) : Fractional :=
  ⟨g.d,-g.b,-g.c,g.a,by simpa [mul_comm g.d] using g.invertible⟩

theorem reverse_at (g : Fractional) {u : ℂ} (h : g.c*u + g.d ≠ 0) :
    g.reverse.c*g.act u + g.reverse.d ≠ 0 ∧ g.reverse.act (g.act u) = u := by
  have e : g.reverse.c*g.act u + g.reverse.d = (g.a*g.d-g.b*g.c)/(g.c*u+g.d) := by
    simp only [reverse,act]
    field_simp
    ring
  have n : g.reverse.c*g.act u + g.reverse.d ≠ 0 := by
    rw [e]; exact div_ne_zero g.invertible h
  refine ⟨n,?_⟩
  rw [act,div_eq_iff n]
  simp only [reverse,act]
  field_simp
  ring

theorem turn {u r : ℂ} (h : u ∈ ball (0:ℂ) 1) (n : ‖r‖ = 1) :
    ∃ g : Fractional, g.act = shift u r ∧ g.c*u+g.d ≠ 0 := by
  have d := shift_denom h h
  have m : r ≠ 0 := norm_ne_zero_iff.mp (n.trans_ne one_ne_zero)
  refine ⟨⟨r,-(r*u),-star u,1,?_⟩,?_,?_⟩
  · rw [show r*1 - -(r*u) * -star u = r*(1-star u*u) by ring]
    exact mul_ne_zero m d
  · funext z
    simp only [act,shift,neg_mul,neg_add_eq_sub,← mul_div_assoc]
    ring
  · simpa only [neg_mul,neg_add_eq_sub] using d

end
end Bolza.Projective.Fractional

namespace Bolza.Crossing
open Filter Topology Metric Tube Poincare.Center Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {f : ℂ → ℂ}
    {L : ℂ × ℂ → X}

structure Exchange (p : X → ℂ → X) (f : ℂ → ℂ) (L : ℂ × ℂ → X) where
  swap : X → X
  opposite : ∀ z w : ℂ, w^2 = f z → swap (L (z,w)) = L (z,-w)
  rotation : ∀ x, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᶠ u in 𝓝 (0:ℂ), swap (p x u) = p (swap x) (a*u)

theorem chart_eq (c : Centered p) (x : X) {u v : ℂ → ℂ} {z : ℂ}
    (a : ContinuousAt u z) (b : ContinuousAt v z) (i : u z = 0) (j : v z = 0)
    (h : ∀ᶠ w in 𝓝 z, p x (u w) = p x (v w)) : u =ᶠ[𝓝 z] v := by
  obtain ⟨l,e,k⟩ := c.op x
  have inj : Set.InjOn (p x) l.source := k ▸ l.injOn
  have o := l.open_source.mem_nhds e
  filter_upwards [h,a (show l.source ∈ 𝓝 (u z) by rwa [i]),
    b (show l.source ∈ 𝓝 (v z) by rwa [j])] with w eq hw hw'
  exact inj hw hw' eq

theorem compare_sheet (c : Centered p) (e : Exchange p f L)
    {U V x y Y : ℂ → ℂ} {z : ℂ}
    (hu : ContinuousAt U z) (hv : ContinuousAt V z) (u0 : U z = 0) (v0 : V z = 0)
    (hy : ContinuousAt y z) (hY : ContinuousAt Y z) (n : y z ≠ 0)
    (s : ∀ᶠ w in 𝓝 z, y w^2 = f (x w)) (t : ∀ᶠ w in 𝓝 z, Y w^2 = f (x w))
    (a : ∀ᶠ w in 𝓝 z, p (L (x z, y z)) (U w) = L (x w, y w))
    (b : ∀ᶠ w in 𝓝 z, p (L (x z, Y z)) (V w) = L (x w, Y w)) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ V =ᶠ[𝓝 z] fun w => r * U w := by
  by_cases d : Y z = y z
  · have nz : Y z + y z ≠ 0 := by rw [d,← two_mul]; exact mul_ne_zero two_ne_zero n
    refine ⟨1,norm_one,?_⟩
    simp only [one_mul]
    apply chart_eq c (L (x z,y z)) hv hu v0 u0
    rw [d] at b
    filter_upwards [a,b,s,t,(hY.add hy).eventually_ne nz] with w i j h k m
    have eq : Y w = y w :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (Y w + y w) * (Y w - y w) = 0 by
        rw [← sq_sub_sq,k,h,sub_self])).resolve_left m)
    rw [j,i,eq]
  obtain ⟨r,hr,rot⟩ := e.rotation (L (x z,y z))
  have neg : ∀ᶠ w in 𝓝 z, Y w = -y w := by
    filter_upwards [s,t,(hY.sub hy).eventually_ne (sub_ne_zero.mpr d)] with w i j m
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (show (Y w + y w) * (Y w - y w) = 0 by rw [← sq_sub_sq,j,i,sub_self])).resolve_right m)
  refine ⟨r,hr,chart_eq c (L (x z,Y z)) hv (continuousAt_const.mul hu) v0
    (by rw [u0,mul_zero]) ?_⟩
  have lim : Tendsto U (𝓝 z) (𝓝 0) := u0 ▸ hu.tendsto
  filter_upwards [a,b,neg,s,lim.eventually rot] with w i j k l law
  rw [j,show L (x z,Y z) = e.swap (L (x z,y z)) by
    rw [e.opposite _ _ s.self_of_nhds,neg.self_of_nhds],← law,i,e.opposite _ _ l,k]

end
end Bolza.Crossing
