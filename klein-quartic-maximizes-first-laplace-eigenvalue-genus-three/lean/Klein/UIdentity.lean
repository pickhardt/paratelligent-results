import UMapping
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Equality of projective disk maps is tested by the minors of a pair
of homogeneous lifts. Changing the orientation conjugates both columns,
so the scalar identity theorem applies for either choice of chart. -/
namespace Klein.Stability.Tiles.Triangulation
open ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

namespace Uniformizer

private theorem same_iff_minors {p q : Triple} (hp : p ≠ 0) (hq : q ≠ 0) :
    SamePoint p q ↔ ∀ i j, p i * q j = p j * q i := by
  constructor
  · rintro ⟨a,_,rfl⟩ i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    obtain ⟨j,hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra! n
      exact hq (funext n)
    have e : p = (p j / q j) • q := by
      funext i
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
      exact h i j
    refine ⟨_,?_,e⟩
    intro t
    rw [t,zero_smul] at e
    exact hp e

variable (u : Uniformizer) (f g : Motion) (b : Bool)

private theorem chart_minors {w : ℂ} (hw : ‖w‖ < 1) :
    u.mapDisk (f.atZ (direct b w)) = u.mapDisk (g.atZ (direct b w)) ↔
    ∀ i j, u.chart f b w i * u.chart g b w j = u.chart f b w j * u.chart g b w i := by
  have h : ‖direct b w‖ < 1 := by rwa [direct_norm]
  rw [u.eq_iff (f.maps h) (g.maps h),same_iff_minors (u.valid _ (f.maps h)).1
    (u.valid _ (g.maps h)).1]
  simp only [chart,orientTriple,←direct_mul,(direct b).injective.eq_iff]

theorem extend {x : ℂ} (hx : ‖x‖ < 1)
    (h : ∃ᶠ z in 𝓝[≠] x, u.mapDisk (f.atZ (direct b z)) = u.mapDisk (g.atZ (direct b z)))
    (z : ℂ) (hz : ‖z‖ < 1) :
    u.mapDisk (f.atZ (direct b z)) = u.mapDisk (g.atZ (direct b z)) := by
  have mx : x ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using hx
  have mz : z ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using hz
  have near : ∀ᶠ w in 𝓝[≠] x, ‖w‖ < 1 := by
    have t : ∀ᶠ w in 𝓝[≠] x, w ∈ ball (0:ℂ) 1 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds mx)
    simpa [mem_ball] using t
  have hol (i j : Fin 3) :
      AnalyticOnNhd ℂ (fun w => u.chart f b w i * u.chart g b w j) (ball 0 1) :=
    fun _ m => ((u.chart_hol f b i).mul (u.chart_hol g b j)).analyticAt
      (isOpen_ball.mem_nhds m)
  apply (u.chart_minors f g b hz).mpr
  intro i j
  refine (hol i j).eqOn_of_preconnected_of_frequently_eq (hol j i)
    (convex_ball (0:ℂ) 1).isPreconnected mx ?_ mz
  exact (h.and_eventually near).mono fun _ r => (u.chart_minors f g b r.2).mp r.1 i j

#print axioms extend
end Uniformizer
end
end Klein.Stability.Tiles.Triangulation

