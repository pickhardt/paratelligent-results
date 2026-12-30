import VAffine

/-! Derivatives on an overlap differ by a scalar change of lift and
a vector in the radial direction. Adjunction removes both ambiguities. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

namespace AffineMap

structure Lift (g : AffineMap) (U : Set ℂ) (p : ℂ → Triple) : Prop where
  op : IsOpen U
  hol : ∀ i, DifferentiableOn ℂ (fun z => p z i) U
  cone : ∀ z ∈ U, Cone (p z)
  reg : ∀ z ∈ U, regular (p z) (velocity p z)
  matches_point : ∀ z, ∀ h : z ∈ U, ofCone (p z) (cone z h) = g.point z

theorem local_lift (g : AffineMap) {x : ℂ} (h : ‖x‖ < 1) :
    ∃ U p, x ∈ U ∧ g.Lift U p := by
  obtain ⟨U,j,o,m,n,hol,reg⟩ := g.charts x h
  let p := fun z => coords j (g.point z)
  have h1 (z) (hz : z ∈ U) := represents (n z hz)
  refine ⟨U,p,m,o,hol,fun z hz => (h1 z hz).choose,?_,fun z hz => (h1 z hz).choose_spec⟩
  intro z hz
  have d : HasDerivAt (fun w => p w j) 0 z := by
    apply (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
    filter_upwards [o.mem_nhds hz] with w hw using normalized (n w hw)
  obtain ⟨i,t⟩ := reg z hz
  exact minor (j:=j) (i:=i) (normalized (n z hz)) d.deriv t

theorem velocities {f h : ℂ → Triple} {x : ℂ}
    (hf : ∀ i, DifferentiableAt ℂ (fun z => f z i) x)
    (hh : ∀ i, DifferentiableAt ℂ (fun z => h z i) x) (hn : h x ≠ 0)
    (same : ∀ᶠ t in 𝓝 x, SamePoint (f t) (h t)) :
    ∃ a b : ℂ, a ≠ 0 ∧ f x = a • h x ∧ velocity f x = a • velocity h x + b • h x := by
  obtain ⟨i,hi⟩ : ∃ i, h x i ≠ 0 := by
    by_contra! hn'
    exact hn (funext hn')
  let c (t : ℂ) := f t i / h t i
  have dc : HasDerivAt c (_root_.deriv c x) x := ((hf i).div (hh i) hi).hasDerivAt
  have rel : ∀ᶠ t in 𝓝 x, c t ≠ 0 ∧ f t = c t • h t := by
    filter_upwards [same,(hh i).continuousAt.eventually_ne hi] with t ht hne
    obtain ⟨r,hr,er⟩ := ht
    have cc : c t = r := by unfold c; rw [er,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hne]
    rw [cc]
    exact ⟨hr,er⟩
  refine ⟨c x,_root_.deriv c x,rel.self_of_nhds.1,rel.self_of_nhds.2,?_⟩
  funext j
  have d := dc.mul (hh j).hasDerivAt
  rw [add_comm] at d
  apply (hf j).hasDerivAt.unique
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [rel] with t ht using congrFun ht.2 j

namespace Lift
variable {g : AffineMap} {U V : Set ℂ} {p q : ℂ → Triple} (u : g.Lift U p)
include u

theorem jet {x} (m : x ∈ U) : Tangent (p x) (velocity p x) :=
  lift_tangent u.op u.hol (fun z h => (u.cone z h).1) (fun z h => (u.cone z h).2) u.reg x m

theorem agree (v : g.Lift V q) {x} (m : x ∈ U) (l : x ∈ V) :
    canonical (p x) (velocity p x) = canonical (q x) (velocity q x) := by
  have eq : ∀ᶠ z in 𝓝 x, SamePoint (p z) (q z) := by
    filter_upwards [u.op.mem_nhds m,v.op.mem_nhds l] with z a b
    exact (ofCone_eq _ _).mp ((u.matches_point z a).trans (v.matches_point z b).symm)
  obtain ⟨a,b,n,e,d⟩ := velocities
    (fun i => (u.hol i).differentiableAt (u.op.mem_nhds m))
    (fun i => (v.hol i).differentiableAt (v.op.mem_nhds l)) (v.cone x l).1 eq
  rw [e,d]
  simpa only [mul_one,one_smul] using (v.jet l).scale n 1 b

end Lift
#print axioms Lift.agree
end AffineMap
end
end Klein.Stability.Tiles.Triangulation
