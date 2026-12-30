import JClassical

/-! # Equivalence of the two basis conventions

The central resolution records a convergent Fourier expansion.
Its partial sums already witness density of the span. This provides
the ordinary Hilbert basis without changing the order of the modes.
-/
namespace Bolza.Quasi
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000

namespace Spectrum
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : Spectrum H)

omit [CompleteSpace H] in
theorem total : ⊤ ≤ (Submodule.span ℝ (Set.range b.fn)).topologicalClosure := by
  intro v _
  let U := Submodule.span ℝ (Set.range b.fn)
  refine U.isClosed_topologicalClosure.mem_of_tendsto (b.complete v) ?_
  refine Eventually.of_forall fun s => U.le_topologicalClosure ?_
  exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

def hilbert : HilbertBasis ℕ ℝ H := HilbertBasis.mk b.orthogonal b.total

theorem hilbert_fn : ⇑b.hilbert = b.fn := HilbertBasis.coe_mk _ _
end Spectrum

namespace Surface
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}

def SpectralData.toDiskBasis (r : SpectralData μ p) : DiskBasis μ p where
  basis := r.b.hilbert
  constant := by rw [r.b.hilbert_fn]; exact r.constant
  lam := r.lam
  ordered := r.ordered
  φ := r.φ
  version i := by rw [r.b.hilbert_fn]; exact r.version i
  smooth i := GreenDisk.disk_two (r.smooth i)
  equation i x := by
    have e := r.eigen i x
    rw [lap_disk (GreenDisk.disk_two (r.smooth i))] at e
    linarith only [e]

theorem basis_iff : Nonempty (DiskBasis μ p) ↔ Nonempty (SpectralData μ p) :=
  ⟨fun ⟨d⟩ => ⟨d.spectralData⟩,fun ⟨r⟩ => ⟨r.toDiskBasis⟩⟩

theorem SpectralData.round_trip (r : SpectralData μ p) :
    r.toDiskBasis.spectralData = r := by
  have ext (d e : SpectralData μ p) (hf : d.b.fn = e.b.fn)
      (hl : d.lam = e.lam) (hp : d.φ = e.φ) : d = e := by
    rcases d with ⟨⟨f,_,_⟩,_,l,_,v,_,_,_⟩
    rcases e with ⟨⟨g,_,_⟩,_,m,_,w,_,_,_⟩
    change f = g at hf
    change l = m at hl
    change v = w at hp
    subst g m w
    rfl
  exact ext _ _ r.b.hilbert_fn rfl rfl

#print axioms SpectralData.toDiskBasis
#print axioms basis_iff
#print axioms SpectralData.round_trip
end Surface
end
end Bolza.Quasi
