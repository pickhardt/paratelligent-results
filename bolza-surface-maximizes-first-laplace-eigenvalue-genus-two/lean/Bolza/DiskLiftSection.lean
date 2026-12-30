import DiskLiftParameter

/-! Solve the local lifting problem first in the chart used to
describe the disk covering, then change charts by the reciprocal map. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def LocalSection (c : ℂ → Point) (i : Bool) (w : Coord) : Prop :=
  ∃ f : Coord → ℂ, AnalyticAt ℂ f w ∧ f w = 0 ∧
    ∀ᶠ z in 𝓝 w, ∀ p, Coordinates i p z → c (f z) = p

theorem make_section {c : ℂ → Point} {i : Bool} {x : ℂ → Coord}
    (a : AnalyticAt ℂ x 0) (h : ∀ᶠ t in 𝓝 (0:ℂ), Coordinates i (c t) (x t))
    (d : deriv (parameter (x 0) ∘ x) 0 ≠ 0) : LocalSection c i (x 0) := by
  let w := x 0
  have u := parameter_analytic w
  obtain ⟨f,hf,he,hi⟩ := invert_parameter (u.comp a) d
  change AnalyticAt ℂ f (parameter w w) at hf
  let F := f ∘ parameter w
  have b : AnalyticAt ℂ F w := hf.comp u
  have e : F w = 0 := he
  have t : Tendsto F (𝓝 w) (𝓝 0) := by rw [← e]; exact b.continuousAt
  have t' : Tendsto (fun z => (x (F z),z)) (𝓝 w) (𝓝 (w,w)) :=
    (a.continuousAt.tendsto.comp t).prodMk_nhds tendsto_id
  refine ⟨F,b,e,?_⟩
  filter_upwards [t.eventually h,t'.eventually (parameter_unique h.self_of_nhds),
    u.continuousAt.tendsto.eventually hi] with z hz hu hv
  exact fun p hp => hu _ _ hz hp hv

private theorem transition {i j : Bool} {w z : Coord} {p : Point}
    (h : Coordinates i p w) (k : Coordinates j p z) :
    ∃ F : Coord → Coord, AnalyticAt ℂ F w ∧ F w = z ∧
      ∀ᶠ u in 𝓝 w, ∀ q, Coordinates i q u → Coordinates j q (F u) := by
  cases h with
  | base p =>
    cases k with
    | base => exact ⟨id,analyticAt_id,rfl,Eventually.of_forall fun _ _ h => h⟩
    | other _ hp =>
      refine ⟨reciprocal,reciprocal_analytic hp,rfl,?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with u hu
      intro q h
      cases h with
      | base q => exact .other q hu
  | pole =>
    cases k
    exact ⟨id,analyticAt_id,rfl,Eventually.of_forall fun _ _ h => h⟩
  | other p hp =>
    cases k with
    | other => exact ⟨id,analyticAt_id,rfl,Eventually.of_forall fun _ _ h => h⟩
    | base =>
      have hn : (reciprocal (p.x,p.y)).1 ≠ 0 := one_div_ne_zero hp
      refine ⟨reciprocal,reciprocal_analytic hn,reciprocal_twice hp,?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually_ne hn] with u hu
      intro q h
      cases h with
      | pole => exact (hu rfl).elim
      | other q hq =>
        rw [reciprocal_twice (z := (q.x,q.y)) hq]
        exact .base q

theorem LocalSection.change {c : ℂ → Point} {i j : Bool} {w z : Coord}
    (s : LocalSection c j z) (h : Coordinates i (c 0) w) (k : Coordinates j (c 0) z) :
    LocalSection c i w := by
  obtain ⟨F,a,e,u⟩ := transition h k
  subst z
  obtain ⟨f,b,d,v⟩ := s
  refine ⟨f ∘ F,b.comp a,d,?_⟩
  filter_upwards [u,a.continuousAt.tendsto.eventually v] with y hy h'
  exact fun p hp => h' _ (hy _ hp)

#print axioms make_section
#print axioms LocalSection.change
end
end Bolza.Geo.DiskCharts
