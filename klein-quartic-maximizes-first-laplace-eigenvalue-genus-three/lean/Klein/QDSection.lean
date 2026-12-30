import QDDescend
import QDRead
import QDInverse

/-! The descended function is holomorphic on the punctured cone.
Local inversion compares any holomorphic arc with one of the disk lifts. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open MeasureTheory ComplexTest
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}
namespace Disks
variable (b : Disks d)

theorem section_on_cone (m : Meets b) (q : harmonicSpace d) :
    ConeSection Cone 2 (b.descend q) where
  scale := b.homogeneous m q
  hol f hf cf := by
    obtain ⟨⟨x,t⟩,ht,e⟩ := b.lifts (f 0) cf.self_of_nhds
    have sp : SamePoint (f 0) (b.germ x 0) := ⟨t,ht,by rw [b.germ_zero];exact e⟩
    obtain ⟨z,r,hz,hr,ez,er,h⟩ := lift_germ f (b.germ x) hf (b.germ_holo x)
      (cf.mono (fun _ v => v.2)) (b.germ_curve x) cf.self_of_nhds.1 (b.germ_reg x) sp
    have hv : Cone (b.germ x 0) := by rw [b.germ_zero]; exact b.vertex x
    have hn : ∀ᶠ t in 𝓝 (0:ℂ), b.germ x t ≠ 0 := by
      obtain ⟨i,hi⟩ : ∃ i, b.germ x 0 i ≠ 0 := by
        by_contra! hn
        exact hv.1 (funext hn)
      filter_upwards [(b.germ_holo x i).continuousAt.eventually_ne hi] with t ht'
      exact fun he => ht' (congrFun he i)
    have co : ∀ᶠ t in 𝓝 (0:ℂ), Cone (b.germ x t) := hn.and (b.germ_curve x)
    have hq : AnalyticAt ℂ (fun w => b.descend q (b.germ x w)) (z 0) := by
      rw [ez]; exact b.read_holo q (b.descend q) (b.value m q) x
    have tc : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [ez] using hz.continuousAt.tendsto
    refine ((hr.fun_pow 2).fun_mul (hq.comp hz)).congr ?_
    filter_upwards [h,hr.continuousAt.eventually_ne er,tc.eventually co] with w hw nr hc
    rw [hw,b.homogeneous m q _ hc _ nr]
    rfl

end Disks
end
end Klein.Stability.Tiles.Triangulation
