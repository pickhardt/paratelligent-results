import DiskCharts
import IChartQuintic

/-! # Point coordinates in the two Bolza patches

The ambient analytic expression for an automorphism can be given in
either algebraic patch. Pass between them by the reciprocal map on
the overlap and recover the point from either coordinate pair.
-/
namespace Bolza.Geo.DiskLift
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000

def equation (i : Bool) := if i then base.rev else base.f
def read (i : Bool) (z : Coord) := basePoint (if i then base.inf z else base.aff z)

variable {i j : Bool} {q : Point} {u v : Coord}

theorem value (a : Coordinates i q u) :
    u.2^2 = equation i u.1 ∧ q = read i u := by
  cases i
  · have b : u.2^2 = base.f u.1 := a.equation
    exact ⟨b,a.unique (basePoint_finite u b)⟩
  · have b : u.2^2 = base.rev u.1 := by rw [base_rev]; exact a.equation
    exact ⟨b,a.unique (basePoint_infinite u b)⟩

theorem unique (a : Coordinates i q u) (b : Coordinates i q v) : u = v := by
  cases a <;> cases b <;> rfl

theorem overlap (a : Coordinates i q u) (b : Coordinates j q v) (h : i ≠ j) : u.1 ≠ 0 := by
  cases a with
  | base p =>
    cases b with
    | base => exact (h rfl).elim
    | other _ k => exact k
  | pole => cases b; exact (h rfl).elim
  | other p k =>
    cases b with
    | other => exact (h rfl).elim
    | base => simpa only [reciprocal,one_div] using inv_ne_zero k

theorem switch (a : Coordinates i q u) (n : u.1 ≠ 0) (h : i ≠ j) :
    Coordinates j q (reciprocal u) := by
  cases a with
  | base p =>
    cases j
    · exact (h rfl).elim
    · exact Coordinates.other p n
  | pole => exact (n rfl).elim
  | other p k =>
    cases j
    · rw [reciprocal_twice (z:=(p.x,p.y)) k]
      exact Coordinates.base p
    · exact (h rfl).elim

def Written (c : ℂ → Point) : Prop :=
  ∃ (i : Bool) (A : ℂ → Coord), AnalyticAt ℂ A 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), Coordinates i (c z) (A z)

theorem of_charts {c : ℂ → Point} {v : ℂ → ℂ} (h : Front c v 0 ∨ Back c v 0) :
    Written c := by
  rcases h with ⟨a,b,f,g,k⟩|⟨a,b,f,g,_,k⟩
  · refine ⟨false,_,f.prod g,?_⟩
    filter_upwards [k] with z hz
    rw [hz.2.1]
    exact basePoint_finite _ hz.1
  · refine ⟨true,_,f.prod g,?_⟩
    filter_upwards [k] with z hz
    rw [hz.2.1]
    exact basePoint_infinite _ hz.1

theorem Written.in_patch {c : ℂ → Point} (h : Written c) (b : Coordinates j (c 0) v) :
    ∃ A : ℂ → Coord, AnalyticAt ℂ A 0 ∧ A 0 = v ∧
      ∀ᶠ z in 𝓝 (0:ℂ), Coordinates j (c z) (A z) := by
  obtain ⟨i,A,a,k⟩ := h
  by_cases e : i = j
  · subst i
    exact ⟨_,a,unique k.self_of_nhds b,k⟩
  have n := overlap k.self_of_nhds b e
  refine ⟨_,(reciprocal_analytic n).comp a,unique (switch k.self_of_nhds n e) b,?_⟩
  filter_upwards [k,a.continuousAt.fst.eventually_ne n] with z l nz
  exact switch l nz e

theorem Written.map {c : ℂ → Point} (h : Written c)
    {m : Point → Point} (a : AnalyticLiftAt m (c 0)) : Written (m ∘ c) := by
  obtain ⟨_,j,_,B,u,b,k⟩ := a
  obtain ⟨A,e,d,t⟩ := h.in_patch u
  have z : AnalyticAt ℂ B (A 0) := by rwa [d]
  refine ⟨j,_,z.comp e,?_⟩
  rw [← d] at k
  filter_upwards [t,e.continuousAt.eventually k] with z r l
  exact l _ r

theorem analytic (i : Bool) (z : ℂ) : AnalyticAt ℂ (equation i) z := by
  cases i
  · exact base.analytic_f _
  · exact base.analytic_rev _

theorem simple (i : Bool) (z : ℂ) (n : equation i z = 0) : deriv (equation i) z ≠ 0 := by
  cases i
  · exact base.simple z n
  · have e : equation true = -base.f := funext base_rev
    rw [e,Pi.neg_apply,neg_eq_zero] at n
    rw [e]
    change deriv (fun w => -base.f w) z ≠ 0
    rw [deriv.neg]
    exact neg_ne_zero.mpr (base.simple z n)

#print axioms Written.map
end
end Bolza.Geo.DiskLift
