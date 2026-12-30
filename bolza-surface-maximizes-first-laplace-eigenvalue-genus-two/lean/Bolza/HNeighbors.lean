import HSmooth
import TwentySupport

/-! Common frame and reduction to two neighboring rows. Inactive
neighbors are replaced by the primary germ on the support complement. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)
open Mirrors.Flag

theorem adjacent_piece (m : MirrorRows q.mirrors d.piece) (i j : Fin 6) {u : ℂ}
    (hu : ‖u‖^2 ≤ 0.23) :
    let y := q.disk i u
    let P := q.component d y i
    ∃ U : ℂ → ℂ, PolynomialGerm U ∧ Aligned (P 0) (U 0) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), q.factor y j z * q.component d y j z = q.factor y j z * U z := by
  intro y P
  by_cases a : y ∈ q.disk j '' Window.innerDisk
  · refine ⟨q.component d y j,(q.active_piece d _ j a).1,?_,Eventually.of_forall fun _ => rfl⟩
    obtain ⟨w,hw,e⟩ := a
    have b := Window.mem_inner.mp hw
    rw [show P 0 = star (d.piece i u) from q.component_zero d i hu]
    exact (by
        have k : q.component d y j 0 = star (d.piece j w) := by
          rw [← e]; exact q.component_zero d j b
        rw [k]
        exact (m.aligned q.lift centered q.lengths hu b e.symm).star_pair)
  · have b : y ∈ q.disk i '' Window.innerDisk := ⟨u,Window.mem_inner.mpr hu,rfl⟩
    refine ⟨P,(q.active_piece d y i b).1,Or.inl rfl,?_⟩
    filter_upwards [q.factor_off y j a] with z h
    rw [h,zero_mul,zero_mul]

theorem reduce_chart (k : Fin 96) {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (s : Pieces .T) (h : ∀ᶠ w in 𝓝 (0:ℂ), let x := p (q.grid.chart k z) w
      q.term (split k).1 x = 1 ∧ q.term (leftSlot k) x = dilate s.A w ∧
      q.term (rightSlot k) x = dilate s.B w) (U V : ℂ → ℂ)
    (l : ∀ᶠ w in 𝓝 (0:ℂ), let y := q.grid.chart k z
      q.factor y (leftSlot k) w * q.component d y (leftSlot k) w =
        q.factor y (leftSlot k) w * U w)
    (r : ∀ᶠ w in 𝓝 (0:ℂ), let y := q.grid.chart k z
      q.factor y (rightSlot k) w * q.component d y (rightSlot k) w =
        q.factor y (rightSlot k) w * V w) :
    let y := q.grid.chart k z
    q.blendChart d y =ᶠ[𝓝 0] fun w =>
      4 * Weight.blend (q.component d y (split k).1) U V (dilate s.A) (dilate s.B) w := by
  intro y
  filter_upwards [Weight.twice (q.three_terms k hz),h,l,r] with w red hw hl hr
  simp only [Tube.scaled,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at red
  have eq := reduce_complex (fun j => q.term j (p y w)) (split k).1
    (leftSlot k) (rightSlot k) red (fun j => q.component d y j w)
  have bot : q.mass (p y w) = 1 + (dilate s.A w + dilate s.B w) := by
    have t := red (fun _ => 1)
    simpa only [mul_one,hw.1,hw.2.1,hw.2.2] using t
  change (∑ j, q.factor y j w * q.component d y j w) =
    q.factor y (split k).1 w * q.component d y (split k).1 w +
    (q.factor y (leftSlot k) w * q.component d y (leftSlot k) w +
      q.factor y (rightSlot k) w * q.component d y (rightSlot k) w) at eq
  rw [q.blended,bot,eq,hl,hr]
  simp only [factor,y,hw.1,hw.2.1,hw.2.2,Complex.ofReal_add,Complex.ofReal_one,one_mul,
    Weight.blend,Weight.num,Weight.den,Weight.lift]

end
end Bolza.Quasi.Surface.Layout
