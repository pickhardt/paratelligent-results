import RPlace
import RArithmetic

/-! Disk motions of the principal congruence subgroup and the three
real places of the field. No bound on deck traces is assumed. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000


namespace Hurwitz

def groupAt (e : ℝ) : Set Motion := {f | ∃ q : Hurwitz, q.principal.Represents e f}

theorem places {e u v : ℝ} (be : 1.246 ≤ e ∧ e ≤ 1.248)
    (bu : -0.446 ≤ u ∧ u ≤ -0.444) (bv : -1.803 ≤ v ∧ v ≤ -1.801) :
    3 ≤ t e^2 ∧ t u^2 < 3 ∧ t v^2 < 3 := by
  have a : 1.79 ≤ t e := by
    unfold t
    nlinarith only [be.1]
  have b : -1.5 ≤ t u ∧ t u ≤ 1.5 := by
    unfold t
    constructor <;> nlinarith only [bu.1,bu.2,sq_nonneg u]
  have c : -1.5 ≤ t v ∧ t v ≤ 1.5 := by
    unfold t
    constructor <;> nlinarith only [bv.1,bv.2]
  exact ⟨by nlinarith only [a],by nlinarith only [b.1,b.2],by nlinarith only [c.1,c.2]⟩

theorem bounds {e : ℝ} (he : cubic e = 0) (hp : 1 < e) :
    ∃ u v : ℝ, (1.246 ≤ e ∧ e ≤ 1.248) ∧
      (-0.446 ≤ u ∧ u ≤ -0.444) ∧ (-1.803 ≤ v ∧ v ≤ -1.801) ∧
      ∀ f ∈ groupAt e, (f.origin ≠ 0 ∨ f.phase ≠ 1) →
        ∃ a b c : ℤ, f.halfTraceSq = ((a:ℝ)+b*e+c*e^2)^2/4 ∧
          |(a:ℝ)+b*u+c*u^2| < 2 ∧ |(a:ℝ)+b*v+c*v^2| ≤ 2 ∧
          7 ∣ (a+2*b+4*c-2) ∧ 7 ∣ (b+4*c) := by
  obtain ⟨_,u,v,_,hu,hv,_,ul,ur,vn⟩ := cubic_roots
  obtain ⟨be,bu,bv⟩ := root_bounds he hu hv hp ul ur vn
  obtain ⟨s,k,l⟩ := places be bu bv
  refine ⟨u,v,be,bu,bv,?_⟩
  rintro f ⟨q,h⟩ ne
  have h1 := q.principal.compact_trace k (q.principal.unit_at he hu h.1)
    (q.principal.nonscalar he hu h ne)
  have h2 := q.principal.compact_trace l (q.principal.unit_at he hv h.1)
    (q.principal.nonscalar he hv h ne)
  obtain ⟨a,b,c,t,m,n⟩ := q.trace_poly he h.1
  rw [t u hu] at h1
  rw [t v hv] at h2
  refine ⟨a,b,c,?_,h1,h2.le,m,n⟩
  rw [q.principal.at_split s h,t e he]

theorem lower {e : ℝ} (he : cubic e = 0) (hp : 1 < e) {f : Motion} (hf : f ∈ groupAt e)
    (ne : f.origin ≠ 0 ∨ f.phase ≠ 1) : (2+3*e+e^2)^2/4 ≤ f.halfTraceSq := by
  obtain ⟨u,v,be,bu,bv,h⟩ := bounds he hp
  obtain ⟨a,b,c,eq,p,q,m,n⟩ := h f hf ne
  rw [eq]
  exact sharp_trace be bu bv p q m n

#print axioms lower
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
