import RCuBase

/-! # Choosing the radial cutoff in an arbitrary parameter at infinity

An auxiliary cutoff in x avoids evaluating the inverse chart on the
compact interior. Its transition is disjoint from the support of the
radial bump. The inverse chart controls both sheets uniformly.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology InfinityChart Metric
open scoped ContDiff
open private Bolza.Geo.Pole.uniform from PPatch
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000

def radialParam (q : ℂ × ℂ → ℂ) (r : Point) := q (back (abscissa r) (ordinate r))

structure Radial (p : ℂ → ℂ × ℂ) (q : ℂ × ℂ → ℂ) (G : ℂ → ℂ) (g : Diff) where
  h : LocalParameter p q
  A : ℝ
  pos : 0 < A
  good : ∀ x y : ℂ, A < ‖x‖ → y^2 = P x → Patch p q G g (back x y)
  D : ContDiffBump (0:ℂ)
  start : A < D.rIn
  d : ContDiffBump (0:ℝ)
  far : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ d.rOut →
    D.rOut < ‖affineX p t‖ ∧ AnalyticAt ℂ p t ∧ q (p t) = t ∧
    affineY p t ^ 2 = P (affineX p t) ∧ affineY p t ≠ 0

namespace Radial
variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {g : Diff}

theorem choose (h : LocalParameter p q)
    (prim : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ G t ∧ HasDerivAt G (differential p g t) t)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ C : Radial p q G g, R < C.D.rIn ∧ C.d.rOut < ε := by
  obtain ⟨A,a,b⟩ := large_patch h prim
  let L := max A R + 1
  have i : A < L := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have j : R < L := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  let D : ContDiffBump (0:ℂ) := ⟨L,L+1,a.trans i,lt_add_one _⟩
  have dp := D.rIn_pos.trans D.rIn_lt_rOut
  have k : ∀ᶠ t in 𝓝 (0:ℂ), ‖(p t).1‖ < D.rOut⁻¹ :=
    h.analytic.continuousAt.fst.norm.eventually (gt_mem_nhds (by
      simpa only [h.center,norm_zero] using (inv_pos.mpr dp)))
  have r : ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 →
      D.rOut < ‖affineX p t‖ ∧ AnalyticAt ℂ p t ∧ q (p t) = t ∧
      affineY p t ^ 2 = P (affineX p t) ∧ affineY p t ≠ 0 := by
    filter_upwards [k,h.analytic.eventually_analyticAt,h.left,
      eventually_nhdsWithin_iff.mp h.ordinary] with t kt atp l o
    intro n
    obtain ⟨eq,ne⟩ := o n
    have u : (p t).1 ≠ 0 := by
      intro m
      exact ne (by simp [affineY,m])
    refine ⟨?_,atp,l,eq,ne⟩
    rw [affineX,one_div,norm_inv]
    exact (lt_inv_comm₀ dp (norm_pos_iff.mpr u)).mpr kt
  obtain ⟨ε₀,hh,sub⟩ := Metric.mem_nhds_iff.mp r
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min he hh)
  let d : ContDiffBump (0:ℝ) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  refine ⟨⟨h,A,a,b,D,i,d,?_⟩,j,(lt_min_iff.mp lt).1⟩
  intro t n ht
  exact sub (mem_ball_zero_iff.mpr ((show ‖t‖ ≤ s from ht).trans_lt (lt_min_iff.mp lt).2)) n

variable (C : Radial p q G g)
include C

theorem recover (r : Point) (big : C.A < ‖abscissa r‖) :
    radialParam q r ≠ 0 ∧ affineX p (radialParam q r) = abscissa r ∧
      affineY p (radialParam q r) = ordinate r := by
  have nz := norm_pos_iff.mp (C.pos.trans big)
  have e : p (radialParam q r) = back (abscissa r) (ordinate r) :=
    (C.good _ _ big (curve_eq r)).inverse
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [n,C.h.center] at e
    exact inv_ne_zero nz (congrArg Prod.fst e.symm)
  · simp [affineX,e,back]
  · rw [affineY,e]
    simp only [back]
    field_simp

theorem tends : ∃ B : ℝ, ∀ r : Point, B < ‖abscissa r‖ →
    ‖radialParam q r‖ < C.d.rIn := by
  have u : q (0,0) = 0 := by simpa only [C.h.center] using C.h.left.self_of_nhds
  have e : ∀ᶠ z in 𝓝 (0:ℂ × ℂ), ‖q z‖ < C.d.rIn :=
    C.h.inverse.continuousAt.norm.eventually (gt_mem_nhds (by simpa only [u,norm_zero] using C.d.rIn_pos))
  obtain ⟨B,_,h⟩ := Bolza.Geo.Pole.uniform e
  exact ⟨B,fun r hr => h _ _ hr (curve_eq r)⟩

#print axioms choose
#print axioms recover
#print axioms tends
end Radial
end
end Bolza.Geo.Pole
