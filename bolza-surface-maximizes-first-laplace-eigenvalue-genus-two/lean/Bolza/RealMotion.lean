import RealCycles
import RealFiber
import GeoCentral

/-! Compare the two realizations on a single topological model of
the fibers. At this stage the sign of the induced change of basis
is unknown. All comparisons use ordinary integral homology. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory RealFamily
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

variable {a : Parameters} (t : DiskProduct (actual a).cover.π)

def firstChart := charts t Quintic.base (segment 0) (Quintic.base_eq a)
def lastChart := charts t (Quintic.target a) (segment 1) (Quintic.target_eq a)

variable (c : Cycles)

def reading (l : unitInterval → t.F) := c.read Quintic.base ((firstChart t).point.symm ∘ l)

theorem read_free (H : unitInterval → unitInterval → t.F) (h : Continuous (Function.uncurry H))
    (e : ∀ u, H u 1 = H u 0) : reading t c (H 0) = reading t c (H 1) := by
  letI := model_t2 t
  letI := model_compact t
  exact c.free _ _ (firstChart t) H h e

theorem read_start (v : Cycle) :
    (actual a).coords t (reading t c) 0 (param v.x v.y) = c.start v := by
  unfold SurfaceFamily.coords reading Cycles.start
  apply congrArg (c.read Quintic.base)
  funext r
  apply (firstChart t).point.injective
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  exact (charts_aff t _ _ (Quintic.base_eq a) _ (v.equation r r.property)).symm

structure Motion where
  e : Change
  sign : (∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
    (∀ u v, symplectic u v = -symplectic (e u) (e v))
  action : ∀ l : unitInterval → t.F, Continuous l → l 1 = l 0 →
    c.read (Quintic.target a) ((lastChart t).point.symm ∘ l) = transpose e (reading t c l)

def motion : Motion t c := by
  letI := model_t2 t
  letI := model_compact t
  let k := c.natural _ _ _ (firstChart t) (lastChart t)
  exact ⟨k.choose,k.choose_spec.1,k.choose_spec.2⟩

namespace Motion
variable {t c} (m : Motion t c)

theorem terminal {x y : ℝ → ℂ} (l : RegularLoop (a.poly 1) x y) :
    c.read (Quintic.target a) ((Quintic.target a).loop x y) =
      transpose m.e ((actual a).coords t (reading t c) 1 (param x y)) := by
  let w := (lastChart t).point ∘ (Quintic.target a).loop x y
  have hw : Continuous w := Quintic.Charts.loop_cont _ (lastChart t) l
  have cl : w 1 = w 0 := by
    apply congrArg (lastChart t).point
    apply congrArg (Quintic.target a).aff
    exact Prod.ext l.closedX l.closedY
  have left : (lastChart t).point.symm ∘ w = (Quintic.target a).loop x y := by
    funext r; exact Equiv.symm_apply_apply _ _
  have right : reading t c w = (actual a).coords t (reading t c) 1 (param x y) := by
    apply congrArg (reading t c)
    funext r
    exact charts_aff t _ _ (Quintic.target_eq a) _ (l.onCurve r r.property)
  rw [← left,m.action _ hw cl,right]

theorem integrate {L : PeriodSpace} (d : c.Abelian (Quintic.target a) L)
    (f : ℂ → ℂ) (hf : a.RegularForm f) (x y : ℝ → ℂ) (l : RegularLoop (a.poly 1) x y) :
    (∑ k, ((actual a).coords t (reading t c) 1 (param x y) k : ℂ) *
      Change.complexify m.e (d.period f) k) =
      ∫ r in Set.Ioc (0:ℝ) 1, deriv x r * f (x r) / y r := by
  rw [dual,← m.terminal l]
  exact d.integral _ (Quintic.first hf) x y l

#print axioms motion
#print axioms integrate
end Motion
end
end Bolza.Geo
