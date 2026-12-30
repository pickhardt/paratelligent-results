import IChartSquare
import IChartChange
import HFirstKind
import RealCurveTopology
import WPointGerm

/-! # Reading inverse charts from the forward uniformizing germs

At a point over a finite abscissa the center selects the affine chart.
At infinity the same argument selects the reciprocal chart. In particular
only the forward analytic expressions of the covering map are used.
-/
namespace Bolza.Crossing
open Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

/-- The local expressions for a map to the two patches of the compactification. -/
def Forward (Y : Geo.Quintic) (p : Y.Curve → ℂ → Y.Curve) : Prop := ∀ o,
    (∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = Y.f (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), p o r = Y.aff (u r,v r)) ∨
    (∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = 0 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = Y.rev (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), p o r = Y.inf (u r,v r))

namespace Forward
variable {Y : Geo.Quintic} {p : Y.Curve → ℂ → Y.Curve}
    (c : Tube.Centered p) (a : Forward Y p)

/-- Finite projection, totalized at the point at infinity. -/
def abscissa : Y.Curve → ℂ
  | none => 0
  | some x => x.val.1

/-- Scale of the algebraic differentials in a centered disk. -/
def factor (p : Y.Curve → ℂ → Y.Curve) (o : Y.Curve) :=
  deriv (fun r => abscissa (p o r)) 0 / 2

theorem reciprocal {u v : ℂ} (n : u ≠ 0) (h : v^2 = Y.rev u) :
    (v/u^3)^2 = Y.f u⁻¹ := by
  rw [div_pow,h,Geo.Quintic.rev,← pow_mul]
  field_simp

include c a

theorem affine (z w : ℂ) (h : w^2 = Y.f z) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = z ∧ v 0 = w ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = Y.f (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), p (Y.aff (z,w)) r = Y.aff (u r,v r) := by
  rcases a (Y.aff (z,w)) with ⟨u,v,f,g,e,m⟩|⟨u,v,_,_,k,_,m⟩
  · have eq := m.self_of_nhds
    rw [c.center,Y.aff_eq (z,w) h,Y.aff_eq (u 0,v 0) e.self_of_nhds] at eq
    have hz : (z,w) = (u 0,v 0) := congrArg Subtype.val (Option.some.inj eq)
    exact ⟨u,v,f,g,(congrArg Prod.fst hz).symm,(congrArg Prod.snd hz).symm,e,m⟩
  · have eq := m.self_of_nhds
    simp [c.center,Y.aff_eq (z,w) h,Geo.Quintic.inf,k] at eq

theorem north :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = Y.rev (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), p none r = Y.inf (u r,v r) := by
  rcases a none with ⟨u,v,_,_,e,m⟩|⟨u,v,f,g,k,e,m⟩
  · have eq := m.self_of_nhds
    simp [c.center,Y.aff_eq (u 0,v 0) e.self_of_nhds] at eq
  · have hh := e.self_of_nhds
    simp [k,Geo.Quintic.rev] at hh
    exact ⟨u,v,f,g,k,hh,e,m⟩

theorem regular (z w : ℂ) (h : w^2 = Y.f z) (n : w ≠ 0) :
    ∃ Z y : ℂ → ℂ, AnalyticAt ℂ Z z ∧ Z z = 0 ∧ deriv Z z ≠ 0 ∧
      factor p (Y.aff (z,w)) = (2 * deriv Z z)⁻¹ ∧
      AnalyticAt ℂ y z ∧ y z = w ∧ (∀ᶠ q in 𝓝 z, y q^2 = Y.f q) ∧
      ∀ᶠ q in 𝓝 z, p (Y.aff (z,w)) (Z q) = Y.aff (q,y q) := by
  obtain ⟨u,v,f,g,k,l,e,m⟩ := affine c a z w h
  obtain ⟨G,o,t⟩ := c.op (Y.aff (z,w))
  have j : InjOn (p (Y.aff (z,w))) G.source := t ▸ G.injOn
  obtain ⟨Z,y,A,b,d,B,i,E,M⟩ := Parameter.ordinary (G.open_source.mem_nhds o) j f g e m k l n
  refine ⟨Z,y,A,b,d,?_,B,i,E,M⟩
  let x := fun r => abscissa (p (Y.aff (z,w)) r)
  have H : ∀ᶠ q in 𝓝 z, x (Z q) = q := by
    filter_upwards [M,E] with q mq eq
    unfold x
    rw [mq,Y.aff_eq _ eq]
    rfl
  have dz : HasStrictDerivAt Z (deriv Z z) z := A.hasStrictFDerivAt.hasStrictDerivAt
  have D := (dz.to_local_left_inverse d H).hasDerivAt
  rw [b] at D
  change deriv x 0 / 2 = _
  rw [D.deriv]
  field_simp
  exact mul_comm _ _

theorem finite (z : ℂ) (h : Y.f z = 0) :
    ∃ (o : Y.Curve) (U y : ℂ → ℂ), AnalyticAt ℂ U 0 ∧ U 0 = 0 ∧ deriv U 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt (fun t : ℂ => z+t^2) t ∧
        ContinuousAt y t ∧ y t ≠ 0 ∧ y t^2 = Y.f (z+t^2) ∧ p o (U t) = Y.aff (z+t^2,y t) := by
  obtain ⟨u,v,f,g,k,_,e,m⟩ := affine c a z 0 (by rw [h]; norm_num)
  obtain ⟨G,o,t⟩ := c.op (Y.aff (z,0))
  have j : InjOn (p (Y.aff (z,0))) G.source := t ▸ G.injOn
  obtain ⟨U,y,A,b,d,E⟩ := Parameter.branch (G.open_source.mem_nhds o) j f g e m k
    (Y.analytic_f z) h (Y.simple z h)
  refine ⟨Y.aff (z,0),U,y,A,b,d,?_⟩
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t T n
  exact ⟨by fun_prop,T.1,T.2.1 n,T.2.2⟩

theorem infinity :
    ∃ (o : Y.Curve) (U y : ℂ → ℂ), AnalyticAt ℂ U 0 ∧ U 0 = 0 ∧ deriv U 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt (fun t : ℂ => (t^2)⁻¹) t ∧
        ContinuousAt y t ∧ y t ≠ 0 ∧ y t^2 = Y.f (t^2)⁻¹ ∧ p o (U t) = Y.aff ((t^2)⁻¹,y t) := by
  obtain ⟨u,v,f,g,k,_,e,m⟩ := north c a
  obtain ⟨G,o,t⟩ := c.op none
  have j : InjOn (p none) G.source := t ▸ G.injOn
  obtain ⟨U,y,A,b,d,E⟩ := Parameter.branch (G.open_source.mem_nhds o) j f g e m k
    (Y.analytic_rev 0) (by simp [Geo.Quintic.rev]) (by rw [Y.rev_deriv]; exact one_ne_zero)
  refine ⟨none,U,(fun t => y t / (t^2)^3),A,b,d,?_⟩
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t T n
  obtain ⟨C,N,R,H⟩ := T
  rw [zero_add] at R H
  have n2 := pow_ne_zero 2 (show t ≠ 0 from n)
  have n6 := pow_ne_zero 3 n2
  refine ⟨(continuousAt_id.pow 2).inv₀ n2,C.div ((continuousAt_id.pow 2).pow 3) n6,
    div_ne_zero (N n) n6,reciprocal n2 R,?_⟩
  simp only [H,Geo.Quintic.inf,if_neg n2]

#print axioms regular
#print axioms finite
#print axioms infinity
end Forward
end
end Bolza.Crossing
