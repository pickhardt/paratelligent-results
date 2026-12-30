import RMobComp

/-! A recentering in the presence of reflected charts. Agreement at the
center determines the remaining motion up to a single phase. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Motion

theorem shift (f d g : Motion) (e : Bool) (z : ℂ) (hz : ‖z‖ < 1)
    (eq : d.atZ g.origin = f.atZ (direct e z)) :
    ∃ r : ℂ, ‖r‖=1 ∧ ∀ t : ℝ, ‖(t:ℂ)‖ < 1 →
      d.atZ (g.atZ t) = f.atZ (direct e (diskChange z r t)) := by
  have h : ‖direct e z‖ < 1 := by cases e <;> simp [direct_value,hz]
  let u := (d.comp g).phase / f.turn (direct e z)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,(d.comp g).unit,f.turn_unit h,div_one]
  let k : Motion := ⟨direct e z,u,h,hu⟩
  have n : f.turn (direct e z) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [f.turn_unit h];norm_num)
  have same (w : ℂ) : (d.comp g).atZ w = (f.comp k).atZ w := by
    have hp : (f.comp k).phase = (d.comp g).phase := mul_div_cancel₀ _ n
    have ho : (d.comp g).origin = (f.comp k).origin := eq
    rw [atZ,atZ,hp,ho]
  refine ⟨direct e u,?_,?_⟩
  · cases e <;> simp [direct_value,hu]
  · intro t ht
    rw [←d.comp_apply g ht,same,f.comp_apply k ht]
    congr 1
    cases e <;> simp [k,atZ,direct_value,diskChange,map_div₀]

#print axioms shift
end Motion
end
end Klein.Stability.Tiles.Triangulation
