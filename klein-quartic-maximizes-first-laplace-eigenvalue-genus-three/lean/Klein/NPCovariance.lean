import NPVariation
/-! Transport of the projected jets gives exactly the phases of the
backward indices, in frames transported with the tiles. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest ComplexColumn
open Column.Trial (backward signedPhase)
def source (k : Symmetry.G) := (perm (item k) (ComplexColumn.member k)).symm
theorem row (k : Symmetry.G) (i : I) (x : Vec) :
    rho k x i = Gallery.phase (item k) i.val * x (source k i) := rfl

theorem polarized (s t m x y u v : ℂ) :
    linearEntry (s*x) (s*y) (t*u) (t*v) m =
      s * conj t * linearEntry x y u v m := by
  change ComplexTest.polar _ _ _ _ _ = _ * ComplexTest.polar _ _ _ _ _
  simp only [ComplexTest.polar,map_mul]
  ring

theorem point_action (k : Symmetry.G) (i j : I) (m : ℂ) (x y : S)
    (p : a.eval.dx a.projected y = rho k (a.eval.dx a.projected x))
    (q : a.eval.dy a.projected y = rho k (a.eval.dy a.projected x)) :
    a.point i j y m = signedPhase true (backward (item k) i j).2.2 *
      a.point (source k i) (source k j) x m := by
  unfold point
  rw [p,q,row,row,row,row,polarized,Gallery.mixed]
  rfl

variable [TopologicalSpace S] {a} {σ : Slides} (d : FrameLaws a σ)
include d in
theorem FrameLaws.covariant (k : Symmetry.G) {m n : S → ℂ}
    (e : ∀ x, n (a.move σ k x) = m x) :
    a.variation n = shift (item k) (a.variation m) := by
  funext i j
  by_cases h : i < 8 ∧ j < 8
  · let r : I := ⟨i,h.1⟩
    let t : I := ⟨j,h.2⟩
    have w : shift (item k) (a.variation m) i j =
        signedPhase true (backward (item k) i j).2.2 *
          a.variation m (source k r) (source k t) := by
      simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,if_pos h]
      rfl
    rw [w,a.entry m,← integral_const_mul]
    change a.variation n r.val t.val = _
    rw [a.entry,← (a.iso σ k).integral_comp' (fun x => a.point r t x (n x))]
    apply integral_congr_ae
    filter_upwards [d.derivative k] with x hx
    rw [e]
    exact a.point_action k r t _ x _ hx.1 hx.2
  · simp [shift,variation,h]

#print axioms FrameLaws.covariant
end Tiles.Triangulation
end
end Klein.Stability
