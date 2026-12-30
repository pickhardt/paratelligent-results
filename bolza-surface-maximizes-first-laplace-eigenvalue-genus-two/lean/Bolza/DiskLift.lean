import DiskLiftSection

/-! The centered covering admits a local analytic section through the
origin in each available chart. Compose with a germ on the surface to
get its analytic disk lift. No regularity of the germ's velocity is
required. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem section_at {c : ℂ → Point} {v : ℂ → ℂ} (a : Front c v 0 ∨ Back c v 0)
    (hv : v 0 ≠ 0) {i : Bool} {w : Coord} (h : Coordinates i (c 0) w) :
    ∃ f : Coord → ℂ, AnalyticAt ℂ f w ∧ f w = 0 ∧
      ∀ᶠ z in 𝓝 w, ∀ p, Coordinates i p z → c (f z) = p := by
  rcases a with ⟨x,y,hx,hy,e⟩|⟨x,y,hx,hy,hz,e⟩
  · have u : ∀ᶠ t in 𝓝 (0:ℂ), Coordinates false (c t) (x t,y t) := by
      filter_upwards [e] with t ht
      rw [ht.2.1]
      exact basePoint_finite _ ht.1
    have d : deriv (parameter (x 0,y 0) ∘ fun t => (x t,y t)) 0 ≠ 0 := by
      rw [e.self_of_nhds.2.2] at hv
      by_cases hn : y 0 = 0
      · rw [if_pos hn] at hv
        rw [parameter,if_pos hn]
        exact hv
      · rw [if_neg hn] at hv
        rw [parameter,if_neg hn]
        exact hv
    exact (make_section (hx.prod hy) u d).change h u.self_of_nhds
  · have u : ∀ᶠ t in 𝓝 (0:ℂ), Coordinates true (c t) (x t,y t) := by
      filter_upwards [e] with t ht
      rw [ht.2.1]
      exact basePoint_infinite _ ht.1
    have d : deriv (parameter (x 0,y 0) ∘ fun t => (x t,y t)) 0 ≠ 0 := by
      have hn : y 0 = 0 := by simpa [hz,rev] using e.self_of_nhds.1
      rw [e.self_of_nhds.2.2,if_pos hz] at hv
      rw [parameter,if_pos hn]
      exact hv
    exact (make_section (hx.prod hy) u d).change h u.self_of_nhds

theorem germ_lift {c : ℂ → Point} {v : ℂ → ℂ} (a : Front c v 0 ∨ Back c v 0)
    (hv : v 0 ≠ 0) (g : CurveGerm) (e : c 0 = g.point g.t) :
    ∃ z : ℂ → ℂ, AnalyticAt ℂ z g.t ∧ z g.t = 0 ∧
      ∀ᶠ t in 𝓝 g.t, c (z t) = g.point t := by
  have h := ChartFrame.coords g
  have k := h.self_of_nhds
  rw [← e] at k
  obtain ⟨f,b,d,u⟩ := section_at a hv k
  have l := g.analytic_x.prod g.analytic_y
  refine ⟨fun s => f (g.x s,g.y s),b.comp₂ g.analytic_x g.analytic_y,d,?_⟩
  filter_upwards [h,l.continuousAt.tendsto.eventually u] with t ht hu
  exact hu _ ht

#print axioms section_at
#print axioms germ_lift
end
end Bolza.Geo.DiskCharts
