import TwentySide

/-! # From two active mirror comparisons to the local error formula -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag
variable {d : ℕ} {t : Family} {e : Fin d → Fin 6 → Axes}

def Reflections (t : Family) (e : Fin d → Fin 6 → Axes) : Prop :=
  ∀ i k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    z ∈ Triangle.T → q.Clean (q.grid.chart k z) →
    ∀ Z : ℂ → ℂ, Nonempty (DiskMap Z (primary k z)) →
    (∀ᶠ w in 𝓝 (0:ℂ), q.point (split k).1 (Tube.scaled p (q.grid.chart k z) w) = Z w) →
    ∀ j, j = leftSlot k ∨ j = rightSlot k →
      q.grid.chart k z ∈ q.disk j '' Window.innerDisk →
      q.Reflection t (e i j) (q.grid.chart k z) j (fun w => (e i (split k).1).raw t (Z w))

theorem overlaps (diff : ∀ (x : Bolza.Mirror.Transition ℝ) (t : Family),
      DifferentiableAt ℝ (transition x t) x.point)
    (h : q.Reflections t e) : q.Overlaps t e := by
  intro i k
  filter_upwards [full_triangle,q.clean k,h i k] with z hz c a
  let y := q.grid.chart k z
  let b := (split k).1
  let l := leftSlot k
  let r := rightSlot k
  obtain ⟨Z,⟨D⟩,pr⟩ := q.principal k hz
  let P := fun w => (e i b).raw t (Z w)
  have sideH := a hz c Z ⟨D⟩ (pr.mono (fun _ g => g.1))
  obtain ⟨el,ol,U,A,ul,hl⟩ := q.fit diff c (sideH l (Or.inl rfl))
  obtain ⟨er,orr,V,B,vr,hr⟩ := q.fit diff c (sideH r (Or.inr rfl))
  let L : Lens.Local := ⟨primary k z,primary_bound k hz,ol,orr,e i b,el,er⟩
  refine ⟨L,Z,P,U,V,A,B,⟨D⟩,rfl,?_,ul,vr,?_⟩
  · exact congrArg ((e i b).raw t) D.center.symm
  filter_upwards [q.three_terms k hz,pr,hl,hr] with w red hp al ar
  let x := Tube.scaled p y w
  have top : ∑ j, q.term j x * (e i j).raw t (q.point j x) =
      P w + (A w * U w + B w * V w) := by
    have m : q.term b x = 1 := hp.2
    have u : q.point b x = Z w := hp.1
    calc
      _ = q.term b x * (e i b).raw t (q.point b x) +
          (q.term l x * (e i l).raw t (q.point l x) +
           q.term r x * (e i r).raw t (q.point r x)) :=
        red (fun j => (e i j).raw t (q.point j x))
      _ = _ := by
        rw [m,u,one_mul]
        exact congrArg (P w + ·) (congrArg₂ (· + ·) al.2 ar.2)
  have bot : q.mass x = 1 + (A w + B w) := by
    have b' : q.term b x = 1 := hp.2
    have s : q.mass x = q.term b x + (q.term l x + q.term r x) := by
      simpa only [mul_one] using red (fun _ => 1)
    exact s.trans (congrArg₂ (· + ·) b' (congrArg₂ (· + ·) al.1 ar.1))
  exact congrArg₂ (· / ·) top bot

#print axioms overlaps
end
end Bolza.Quasi.Surface.Layout
