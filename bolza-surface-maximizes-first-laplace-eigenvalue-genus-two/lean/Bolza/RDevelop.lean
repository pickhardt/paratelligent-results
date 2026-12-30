import RChart
import RGlue
import RDeck
import QClasses

/-! # A primitive on the marked disk

On a punctured neighborhood the abscissa is a coordinate. Two smooth
potentials have identical derivatives there. Continuity of the first
derivatives fills the missing point. Radial continuation now produces
one primitive on the full disk.
-/
namespace Bolza.Geo
open Quintic PeriodSym.Curve GeoProducts Filter Topology Metric
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

theorem fderiv_match {t : ℂ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℝ 1 f t) (hg : ContDiffAt ℝ 1 g t)
    (e : ∀ᶠ z in 𝓝[≠] t, fderiv ℝ f z = fderiv ℝ g z) :
    ∃ a : ℂ, ∀ᶠ z in 𝓝 t, f z = g z + a := by
  have at_t : fderiv ℝ f t = fderiv ℝ g t :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hf.fderiv_right (m:=0) (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg.fderiv_right (m:=0) (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) e
  have eq : ∀ᶠ z in 𝓝 t, fderiv ℝ f z = fderiv ℝ g z := by
    rw [eventually_nhdsWithin_iff] at e
    filter_upwards [e] with z hz
    by_cases a : z = t
    · exact a ▸ at_t
    exact hz a
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp
    (eq.and ((hf.eventually (by simp)).and (hg.eventually (by simp))))
  obtain ⟨a,ha⟩ := (isOpen_ball (x:=t) (ε:=r)).exists_eq_add_of_fderiv_eq
    (convex_ball t r).isPreconnected
    (fun z hz => ((H hz).2.1.differentiableAt le_rfl).differentiableWithinAt)
    (fun z hz => ((H hz).2.2.differentiableAt le_rfl).differentiableWithinAt)
    (fun _ hz => (H hz).1)
  exact ⟨a, (show ∀ᶠ z in 𝓝 t, z ∈ ball t r from ball_mem_nhds t hr).mono (fun _ hz => ha hz)⟩

namespace UniformDisk
variable (b : UniformDisk base) (x : base.Curve)

def atPoint (z : ℂ) := basePoint (b.cover x z)
def projX (z : ℂ) := abscissa (b.atPoint x z)

structure Pulls (α : TangentForm) (F : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ F z
  read : ∀ z ∈ ball (0:ℂ) 1, P (b.projX x z) ≠ 0 → ∀ v : ℂ,
    fderiv ℝ F z v = α (b.atPoint x z) (deriv (b.projX x) z * v)

variable (o : Crossing.OrdinaryProjection base b.cover)
include o in
theorem develop (α : TangentForm) (h : LocallyExact (fun _ => 1) α) :
    ∃ F : ℂ → ℂ, b.Pulls x α F := by
  choose! f hf df using fun t ht => b.closed_pull o x (t:=t) ht h
  have patch : ∀ t ∈ ball (0:ℂ) 1, ∀ᶠ s in 𝓝 t,
      ∃ a : ℂ, ∀ᶠ z in 𝓝 s, f t z = f s z + a := by
    intro t ht
    have ct : ContDiffAt ℝ 1 (f t) t := (hf t ht).of_le (by simp)
    filter_upwards [isOpen_ball.mem_nhds ht,ct.eventually (by simp),(df t ht).eventually_nhds]
      with s hs cs ds
    apply fderiv_match cs ((hf s hs).of_le (by simp))
    filter_upwards [b.ordinary_near o x hs,ds.filter_mono nhdsWithin_le_nhds,
      (df s hs).filter_mono nhdsWithin_le_nhds] with z hz ha hb
    exact ContinuousLinearMap.ext fun v => (ha hz.1 v).trans (hb hz.1 v).symm
  obtain ⟨G,k⟩ := disk_glue f patch
  refine ⟨G,fun t ht => ?_,fun t ht reg v => ?_⟩
  · obtain ⟨a,ha⟩ := k t ht
    exact ((hf t ht).add (contDiffAt_const (c:=a))).congr_of_eventuallyEq ha
  · obtain ⟨a,ha⟩ := k t ht
    have e : G =ᶠ[𝓝 t] (fun z => f t z + a) := ha
    rw [e.fderiv_eq, fderiv_add_const]
    exact (df t ht).self_of_nhds reg v

#print axioms develop
end UniformDisk
end
end Bolza.Geo
