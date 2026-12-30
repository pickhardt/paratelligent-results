import Mathlib.Data.Complex.FiniteDimensional
import NPeriodJoin
import ExactLoopsArc
import IPeriodPair
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # Connecting regular loops on the double cover

For a connector only the abscissae of the endpoints matter. Any sign
change on the second sheet can be compensated by reversing the second
loop. Local analytic lifts therefore make reachability an open and
closed condition in the plane with the five roots removed.
-/
namespace Bolza.Geo.PeriodWalk
open Set Filter Topology Metric PC.MarkedCycles
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {P : Quintic} {u v w : ℂ}

def Reach (P : Quintic) (u v : ℂ) : Prop :=
  ∃ p : PeriodWalk P, p.x 0 = u ∧ p.x 1 = v

theorem Reach.symm (h : Reach P u v) : Reach P v u := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨p.rev,by simp [rev,time],by simp [rev,time]⟩

theorem Reach.trans (h : Reach P u v) (k : Reach P v w) : Reach P u w := by
  obtain ⟨p,hp,gp⟩ := h
  obtain ⟨q,hq,gq⟩ := k
  have x := gp.trans hq.symm
  have e : p.y 1 ^ 2 = q.y 0 ^ 2 := by
    rw [p.onCurve 1 (by simp),q.onCurve 0 (by simp),x]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with y|y
  · exact ⟨p.join q x y,by simp [hp],by simp [gq]⟩
  · exact ⟨p.join q.flip x y,by rw [join_x0,hp],by rw [join_x1];exact gq⟩

theorem nearby (hu : P.f u ≠ 0) : ∀ᶠ z in 𝓝 u, Reach P u z := by
  let y := (P.f u)^(1/2:ℂ)
  have ey : y^2 = P.f u := by
    unfold y
    rw [← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]
  have n : y ≠ 0 := fun e => hu (by rw [← ey,e];norm_num)
  let p := const (P:=P) u y ey n
  have h : RegularLoop P.f p.x p.y := p.closed rfl rfl
  let r := Natural.Lift.root P p.x p.y 0
  have lift : AnalyticAt ℂ r u ∧ r u = y ∧ ∀ z, r z ^ 2 = P.f z :=
    Natural.Lift.sheet h 0 (by simp)
  obtain ⟨an,e,g⟩ := lift
  have near : ∀ᶠ z in 𝓝 u, ContinuousAt r z ∧ r z ≠ 0 :=
    (an.eventually_analyticAt.mono fun _ h' => h'.continuousAt).and
      (an.continuousAt.eventually_ne (e.trans_ne n))
  obtain ⟨ε,pos,hε⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [ball_mem_nhds u pos] with z hz
  let l : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap u z
  have good (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt r (l t) ∧ r (l t) ≠ 0 :=
    hε ((convex_ball u ε).lineMap_mem (mem_ball_self pos) hz ht)
  let b : PeriodWalk P := {
    x := l
    y := r ∘ l
    diff := fun _ _ => l.differentiableAt
    smooth := (continuousOn_const (c:=l.linear 1)).congr (fun t _ => l.deriv)
    lift := fun t ht => ((good t ht).1.comp l.differentiableAt.continuousAt).continuousWithinAt
    onCurve := fun _ _ => g _
    nonzero := fun t ht => (good t ht).2
  }
  exact ⟨b,by simp [b,l],by simp [b,l]⟩

theorem reach (hu : P.f u ≠ 0) (hv : P.f v ≠ 0) : Reach P u v := by
  let S := {x | P.f x = 0}ᶜ
  have pc : IsPreconnected S :=
    ((P.horner.count P.simple).1.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex];norm_num)).2
  let U := {z | P.f z ≠ 0 ∧ Reach P u z}
  let V := {z | P.f z ≠ 0 ∧ ¬ Reach P u z}
  have cf : Continuous P.f := by
    obtain ⟨a,b,c,d,e,g⟩ := P.monic
    rw [funext g]
    fun_prop
  have ou : IsOpen U := isOpen_iff_mem_nhds.mpr (by
    intro z hz
    filter_upwards [cf.continuousAt.eventually_ne hz.1,nearby hz.1] with x xn e
    exact ⟨xn,hz.2.trans e⟩)
  have ov : IsOpen V := isOpen_iff_mem_nhds.mpr (by
    intro z hz
    filter_upwards [cf.continuousAt.eventually_ne hz.1,nearby hz.1] with x xn e
    exact ⟨xn,fun k => hz.2 (k.trans e.symm)⟩)
  have sub : S ⊆ U ∪ V := by
    intro z hz
    exact (em (Reach P u z)).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,_,a,b⟩ := pc U V ou ov sub
    ⟨u,hu,hu,(nearby hu).self_of_nhds⟩ ⟨v,hv,hv,bad⟩
  exact b.2 a.2

#print axioms reach
end
end Bolza.Geo.PeriodWalk
