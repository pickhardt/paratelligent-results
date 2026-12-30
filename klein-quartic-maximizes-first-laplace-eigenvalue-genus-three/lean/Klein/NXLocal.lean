import NWShear
import NCSeed
/-! Real pairing in the collar frames. Both coefficients carry
the same weight-two phase, so their inner product is a scalar. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Real Finset Set ComplexTest
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

namespace Axial
variable (B : Axial)

/-- Rotate the local coefficient `-i conj(Q)` to the surface frame,
conjugating it first if the axial frame reverses orientation. -/
def harmonic (Q : ℂ) : ℂ :=
  ((B.c:ℂ) + Complex.I * B.s)^2 * ⟨-Q.im,-B.sign * Q.re⟩

theorem paired (t : ℝ) (Q : ℂ) :
    2 * ⟪B.field t,B.harmonic Q⟫ = -t * Q.re := by
  calc
    _ = -t * Q.re * (B.c^2 + B.s^2)^2 * B.sign^2 := by
      rw [real_inner_comm]
      simp [field,harmonic,real_inner_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex,
        RCLike.inner_apply,pow_two]
      ring
    _ = _ := by rw [B.unit,B.orientation]; ring

end Axial

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} {g : ℝ} {D : Gallery.Readout}

theorem Strip.real_pullback {w : Gallery.Collar g} (u : Strip μ w)
    (F : S → ℝ) (P : ℝ × ℝ → ℝ) (h : Integrable P (rectangle w))
    (e : ∀ᵐ y ∂rectangle w, w.density y.2 ^ 2 * F (u.chart y) = P y) :
    IntegrableOn F u.region μ ∧ (∫ x in u.region, F x ∂μ) = ∫ y, P y ∂rectangle w := by
  obtain ⟨hi,he⟩ := u.pullback (fun x => (F x:ℂ)) (fun y => (P y:ℂ)) h.ofReal
    (by filter_upwards [e] with y hy; rw [Complex.real_smul,← Complex.ofReal_mul,hy])
  rw [integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_inj] at he
  exact ⟨by simpa using hi.re,he⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [TopologicalSpace S]
  {a : Triangulation H μ ν g} {M : Glass.Mirrors g D}

def flatPoint (x : ℝ × ℝ) := (x.1:ℂ) + x.2 * Complex.I

structure Restriction (d : Seed a) (q : Shear a M) (p : HolomorphicPeriods M.count) where
  length : ∀ k, (M.collar k).L = p.L k
  height : Fin M.count → ℝ → ℝ
  height_eq : ∀ k, ∀ t ∈ Icc 0 (M.collar k).R, arctan (sinh (height k t)) = t
  narrow : ∀ k, ∀ t ∈ Icc 0 (M.collar k).R, height k t ∈ Icc (-0.98:ℝ) 0.98
  transition : ∀ k z, ∀ᵐ x ∂rectangle (M.collar k),
    ((M.collar k).density x.2 ^ 2) • d.field z ((q.strip k).chart x) =
      (q.axes k x).harmonic (p.q k z (flatPoint x))

namespace Restriction
variable {d : Seed a} {q : Shear a M} {p : HolomorphicPeriods M.count} (r : Restriction d q p)
def weight (k : Fin M.count) (z : Parts) (x : ℝ × ℝ) :=
  -((M.collar k).rate x.2).re * (p.q k z (flatPoint x)).re

include r
theorem local_pair (k : Fin M.count) (z : Parts) :
    ∀ᵐ x ∂rectangle (M.collar k),
      (M.collar k).density x.2 ^ 2 * (2 * ⟪q.m ((q.strip k).chart x),
        d.field z ((q.strip k).chart x)⟫) = weight (M:=M) (p:=p) k z x := by
  filter_upwards [q.localField k,r.transition k z] with x hx ht
  rw [mul_left_comm,← real_inner_smul_right,hx,ht,Axial.paired]
  rfl

end Restriction
end
end Klein.Stability.Tiles.Triangulation
