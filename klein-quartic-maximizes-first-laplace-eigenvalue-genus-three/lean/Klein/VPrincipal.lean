import VBasis
import VLevel
import VSplitAction

/-! Projective action of the principal norm-one group in the upper
half-plane. The description uses the order presentation of Katz,
Schaps and Vishne, Theorem 4.2, and the ideal in their Example 6.2. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

open Hurwitz
namespace KSV

def principalGroup : Set SplitMatrix := {m |
  m.det = 1 ∧ ∃ a ∈ integers, ∃ b ∈ integers, ∃ c ∈ integers, ∃ d ∈ integers,
    m = 1 + (2-eta) • (a • (1 : SplitMatrix) + b • I2 + c • J3 + d • (I2*J3))}

theorem same : principalGroup = level := by
  ext m
  constructor
  · rintro ⟨n,a,ha,b,hb,c,hc,d,hd,r⟩
    exact ⟨n,_,⟨a,ha,b,hb,c,hc,d,hd,rfl⟩,by rw [basis,r]⟩
  · rintro ⟨n,p,⟨a,ha,b,hb,c,hc,d,hd,rfl⟩,r⟩
    exact ⟨n,a,ha,b,hb,c,hc,d,hd,by rw [r,basis]⟩

theorem orbit_iff {z y : ℂ} (h : ‖z‖ < 1) (k : ‖y‖ < 1) :
    Related gamma z y ↔
      ∃ m ∈ principalGroup, realFrac m (upperPoint z) = upperPoint y := by
  rw [same]
  constructor
  · rintro ⟨f,⟨q,e⟩,rfl⟩
    exact ⟨_,mem q e.1,by rw [←q.principal.eval e,upper_act q e.1 h]; rfl⟩
  · rintro ⟨m,n,u⟩
    obtain ⟨q,w,rfl⟩ := (exact_level m).mp n
    obtain ⟨f,e⟩ := q.principal.represented split_place w
    refine ⟨f,⟨q,e⟩,?_⟩
    have eq : q.principal.act z = y :=
      upper_injective (q.principal.maps w h) k ((upper_act q w h).trans u)
    simpa only [q.principal.eval e] using eq

theorem onto {w : ℂ} (h : 0 < w.im) : ∃ z, ‖z‖ < 1 ∧ upperPoint z = w := by
  have n : w + Complex.I ≠ 0 := by
    intro a
    have b := congrArg Complex.im a
    simp at b
    linarith
  have s : ‖w - Complex.I‖ < ‖w + Complex.I‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
    linarith
  have a : ‖(w-Complex.I)/(w+Complex.I)‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr n)).mpr s
  refine ⟨_,a,?_⟩
  rw [upperPoint,div_eq_iff (upper_den_ne a)]
  field_simp
  ring

#print axioms same
#print axioms orbit_iff
#print axioms onto
end KSV
end
end Klein.Stability.Tiles.Triangulation
