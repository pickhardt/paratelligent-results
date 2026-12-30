import WAcross
import WMatch
import WEigen
import WOnto

/-! # The ordinary scalar spectrum of the plane quartic

The data here are functions on the quotient. There are no hypotheses
about L² representatives on the cut, the choice of a jet, the action
of a symmetry on an eigenfunction, or the two banks of a side. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

open _root_.Metric Hurwitz DeckFrame Symmetry.Canonical ComplexColumn

structure Spectrum (u : UpperUniformization) (g : ℝ) where
  scalar : ScalarSpectrum g
  basis : HilbertBasis ℕ ℝ (RealL2 u.area)
  f : ℕ → KleinCurve → ℝ
  reads : ∀ n, ∀ᵐ x ∂u.area, basis n x = f n x
  smooth : ∀ n, ContDiffOn ℝ 2 (diskRead u (f n)) (ball (0:ℂ) 1)
  equation : ∀ n (i : Face) (z : ℂ), z ∈ Hurwitz.sector →
    lapAt (diskRead u (f n) ∘ place i) z = scalar.eigen n * diskRead u (f n) (place i z)

namespace Spectrum
variable {u : UpperUniformization} {g : ℝ} (s : Spectrum u g)

def cutBasis : HilbertBasis ℕ ℝ Bulk :=
  let e := LinearIsometryEquiv.ofSurjective (alongCut u) (alongCut_surjective u)
  HilbertBasis.ofRepr (e.symm.trans s.basis.repr)

theorem cut_eq (n : ℕ) : s.cutBasis n = alongCut u (s.basis n) := rfl

theorem on_faces (n : ℕ) : ∀ᵐ x ∂μ, s.cutBasis n x = diskRead u (s.f n) (place x.1 x.2.val) := by
  rw [cut_eq]
  filter_upwards [alongCut_ae u (s.basis n),u.measure.quasiMeasurePreserving.ae (s.reads n)]
    with x e d
  exact e.trans d

theorem represented (n : ℕ) : ∃ w : D, includeL w = s.cutBasis n ∧ Matches w.val ∧
    delta w.val = s.scalar.eigen n • includeL w := by
  obtain ⟨P,h,e⟩ := capped (s.smooth n)
  obtain ⟨w,j⟩ := smooth_jet P h
  refine ⟨w,?_,match_jet P h (across_read u _ P e) w j,eigen_of_chart e (s.equation n) w j⟩
  apply Lp.ext
  filter_upwards [j.value,s.on_faces n] with x r t
  have k := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num : (0.301:ℝ) < 0.4)
  exact r.trans ((e _ _ k).trans t.symm)

def mode (i : ℕ) : D := (s.represented i).choose

theorem values : includeL ∘ s.mode = ⇑s.cutBasis :=
  funext fun i => (s.represented i).choose_spec.1

def eigenbasis : Eigenbasis g where
  scalar := s.scalar
  mode := s.mode
  global i := (s.represented i).choose_spec.2.1
  eigen i := (s.represented i).choose_spec.2.2
  orthonormal := by rw [s.values]; exact s.cutBasis.orthonormal
  dense := by rw [s.values,s.cutBasis.dense_span]

theorem lift (n : ℕ) : Lift (s.eigenbasis.mode n) := by
  refine ⟨diskRead u (s.f n),s.smooth n,period _ _,?_⟩
  change ∀ᵐ x ∂μ, (includeL ∘ s.mode) n x = _
  rw [s.values]
  exact s.on_faces n

#print axioms represented
#print axioms eigenbasis
#print axioms lift
end Spectrum
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
