import XPosition
import XRoute
/-! The explicit straight and circular arcs have constant Euclidean
speed. Division by the disk factor gives the hyperbolic arclength. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

open Klein.Column
theorem pt_diff (s : Wall) (y : ℝ) :
    HasDerivAt (pt s) ((‖Slice.speed s‖ / 2 : ℝ) • unitDir s false y) y := by
  have c : HasDerivAt (fun t : ℝ => Slice.center t) ((1:ℂ)/2) y := by
    simpa [Slice.center] using (((hasDerivAt_id' y).ofReal_comp.const_add (1:ℂ)).div_const 2)
  rw [Complex.real_smul,Complex.ofReal_div,Glass.speed]
  fin_cases s
  · convert c.const_mul ((edgeQ:ℂ)*geoPhase t₀) using 1
    simp [Slice.speed,unitDir,Slice.mirror,Slice.rotate,Slice.straight,Slice.line]
    ring
  · convert c.const_mul ((edgeP:ℂ)*geoPhase 0) using 1
    simp [Slice.speed,unitDir,Slice.mirror,Slice.rotate,Slice.straight,Slice.line]
    ring
  · convert (((c.const_mul (-(Complex.I * Column.angle))).cexp).const_mul (geoRad:ℂ)).const_sub
      (ht:ℂ) using 1
    simp [Slice.speed,unitDir,Slice.mirror,Slice.rotate,Slice.circular,Slice.arc,Slice.spiral]
    ring

theorem pt_arc (b : ℕ) (y : ℝ) (hy : y ∈ Atlas.interval) :
    HasDerivAt (pt (Glass.wallAt b))
      ((Glass.jac b y * Glass.gauge b y) • unitDir (Glass.wallAt b) false y) y := by
  have p : factor (pt (Glass.wallAt b) y) ≠ 0 := by
    linarith only [(Atlas.conformal (Glass.wallAt b) y (abs_le.mpr hy)).1]
  rw [show Glass.jac b y * Glass.gauge b y = ‖Slice.speed (Glass.wallAt b)‖ / 2 by
    unfold Glass.jac Glass.gauge Atlas.density
    field_simp
    ring]
  exact pt_diff _ _

def mark (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, Atlas.length (pathWall k)
def station (n : ℕ) := pos (path n) (backwards n) (mark n)

theorem next_mark (n : ℕ) : mark (n+1) = mark n + Atlas.length (pathWall n) :=
  Finset.sum_range_succ _ _

theorem marks : StrictMono mark := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [next_mark]
  exact lt_add_of_pos_right _ (length_pos (path n))

theorem mark_zero : mark 0 = 0 := by simp [mark]

theorem mark_pos : 0 < mark 18 := mark_zero ▸ marks (by decide : 0 < 18)

#print axioms pt_arc
#print axioms mark_pos
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
