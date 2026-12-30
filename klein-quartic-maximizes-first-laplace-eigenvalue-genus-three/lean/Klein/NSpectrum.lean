import NShort
import NRepeat

/-! # The bounds on the spectrum of the quartic
Its lengths are known below 5.2: exactly 21 primitive geodesics, all of the same length.
Selberg's trace formula then bounds the number of its low eigenvalues, and the
symmetries give each of them multiplicity at least six. Sharper bounds
are due to Fortier Bourque and Petri. -/
namespace Klein.Quartic
open MeasureTheory Set Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard Stability.Tiles.Triangulation.Standard.Broken
open Klein.Fuchs
noncomputable section
set_option maxHeartbeats 1600000

/-- The spectral theorem for the Laplacian on the curve: an orthonormal basis of smooth
eigenfunctions, with eigenvalues increasing from zero, which is simple. -/
structure Levels (u : UpperUniformization) where
  eigen : ℕ → ℝ
  monotone : Monotone eigen
  zero : eigen 0 = 0
  simple : 0 < eigen 1
  basis : HilbertBasis ℕ ℝ (RealL2 u.area)
  f : ℕ → KleinCurve → ℝ
  reads : ∀ n, ∀ᵐ x ∂u.area, basis n x = f n x
  smooth : ∀ n, ContDiffOn ℝ 2 (diskRead u (f n)) (_root_.Metric.ball (0:ℂ) 1)
  equation : ∀ n (i : Stability.Tiles.Atlas.Face) (z : ℂ), z ∈ Hurwitz.sector →
    lapAt (diskRead u (f n) ∘ DeckFrame.place i) z = eigen n * diskRead u (f n) (DeckFrame.place i z)

variable {u : UpperUniformization} (s : Levels u)

theorem Levels.six (gauss : ChamberGauss) (n : ℕ) (pos : 0 < s.eigen n) (low : s.eigen n < 10) :
    ∃ t : Finset ℕ, 6 ≤ t.card ∧ ∀ i ∈ t, s.eigen i = s.eigen n := by
  let e := LinearIsometryEquiv.ofSurjective (alongCut u) (alongCut_surjective u)
  let b : HilbertBasis ℕ ℝ Bulk := HilbertBasis.ofRepr (e.symm.trans s.basis.repr)
  have cut (n : ℕ) : b n = alongCut u (s.basis n) := rfl
  choose P h eq using fun n => capped (s.smooth n)
  have near (x : Faces) : ‖x.2.val‖ < 0.4 := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  refine Repeat.six gauss.all.laws b (ev:=s.eigen) (P:=P) (fun n => ⟨h n,across_read u _ (P n) (eq n),fun i z hz => ?_⟩) (fun n => ?_) n pos low
  · have r : ‖z‖ < 0.4 := (Hurwitz.sector_radius hz).trans_lt (by norm_num)
    rw [lapAt_loc (g:=diskRead u (s.f n) ∘ DeckFrame.place i) (eq n i) z r,s.equation n i z hz,eq n i z r]
  · rw [cut]
    filter_upwards [alongCut_ae u (s.basis n),u.measure.quasiMeasurePreserving.ae (s.reads n)] with x a d
    exact (a.trans d).trans (eq n x.1 x.2.val (near x)).symm

theorem root_seven : (2.7084:ℝ) ≤ 2*(4-Real.sqrt 7) := by
  have : Real.sqrt 7 ≤ 2.6458 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith

variable {l : ℕ → ℝ} (G : Geodesics Order.quartic l)

/-- Indices of positive eigenvalues, counted from zero. -/
theorem shifted {t : Finset ℕ} (h : ∀ i ∈ t, 0 < s.eigen i) :
    ∃ r : Finset ℕ, r.card = t.card ∧ ∀ i ∈ r, i+1 ∈ t := by
  classical
  have p (i : ℕ) (hi : i ∈ t) : i-1+1 = i := by
    have : i ≠ 0 := fun e => by have := h i hi; rw [e,s.zero] at this; exact this.false
    omega
  refine ⟨t.image (·-1),Finset.card_image_of_injOn fun i hi j hj e => ?_,fun i hi => ?_⟩
  · rw [←p i hi,←p j hj]; exact congrArg (·+1) e
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi; rwa [p j hj]

include G in
/-- The bounds. -/
def Levels.scalar {g : ℝ} (first : s.eigen 1 = g) (gauss : ChamberGauss) (selberg : StandardTrace (fun i => s.eigen (i+1)) l) : ScalarSpectrum g :=
  have L := Order.short_list G
  have pos (i : ℕ) : 0 < s.eigen (i+1) := s.simple.trans_le (s.monotone (by omega))
  have few (t : Finset ℕ) (p : ∀ i ∈ t, 0 < s.eigen i) (h : ∀ i ∈ t, s.eigen i ≤ 2.575) : t.card < 6 := by
    obtain ⟨r,c,hr⟩ := shifted s p
    rw [←c]; exact Exact.low_count selberg L pos r fun i hi => h _ (hr i hi)
  { eigen := s.eigen
    monotone := s.monotone
    zero := s.zero
    one := first
    lower := by
      rw [←first]
      refine lt_of_not_ge fun low => ?_
      obtain ⟨t,c,e⟩ := s.six gauss 1 s.simple (by linarith)
      exact absurd (few t (fun i hi => by rw [e i hi]; exact s.simple) fun i hi => by rw [e i hi]; linarith) (by omega)
    upper := by
      rw [←first]
      obtain ⟨i,hi⟩ := Exact.first_le selberg L
      exact ((s.monotone (by omega : 1 ≤ i+1)).trans hi.le).trans root_seven
    multiplicity := fun j p h => s.six gauss j p (by linarith)
    low := fun t h => few t (fun i hi => by linarith [(h i hi).1]) fun i hi => (h i hi).2
    middle := fun t h => by
      obtain ⟨r,c,hr⟩ := shifted s (t:=t) fun i hi => by linarith [(h i hi).1]
      rw [←c]; exact Exact.middle_count selberg L pos r fun i hi => h _ (hr i hi) }

/-- The spectrum in the form used by the comparison. -/
def Levels.spectrum {g : ℝ} (first : s.eigen 1 = g) (gauss : ChamberGauss) (selberg : StandardTrace (fun i => s.eigen (i+1)) l) : Spectrum u g :=
  ⟨s.scalar G first gauss selberg,s.basis,s.f,s.reads,s.smooth,s.equation⟩

#print axioms Levels.spectrum
end
end Klein.Quartic
