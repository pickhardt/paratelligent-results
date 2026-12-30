import NFinal

/-! # Two-surface spectral comparison

For a fixed competitor, the crossing expansion uses its own scalar
basis. The central basis and heat trace give the separate Bolza estimate.
No spectral or holomorphic data at a third moduli point enter the proof.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Filter Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
set_option maxRecDepth 46000

variable {D : ChosenDisks} {ρ : Point → ℝ} {x : Moduli}

/-- Strict comparison against a single high-gap normalized representative. -/
theorem SharedMetric.pointwise (a : SharedMetric D ρ) (s : CentralSpectral (sharedBase D))
    (l : ClassicalPeriods) (T : Crossing.Uniformized x) (normal : T.Y.Normal)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun y => T.cover y z)
    (o : Crossing.AlgebraicDisks T) (v : DiskBasis (area T.ν) T.cover)
    (ne : x ≠ Quintic.base.moduli) (high : 3.838886 ≤ T.gap) :
    T.gap < (sharedBase D).gap := by
  let c := (o.charts meas).raw.normalized normal
  let four := Crossing.DiskOps.four (M:=T) v.spectralData c.meas c.forms c.isometric
  obtain ⟨f⟩ := (c.toCurveForms four.contractions.expansion).forms
  let m := a.data s
  let k := l.k.bilinear l.a.pairing m.density
  have u := a.energy s.mark s.sides s.meas m.density
  have transport := transport_of_pairing l.a.basis.separate m k l.a.primitives l.eh l.a.basis.paired
  obtain ⟨h,size,cap,q,φ,real,same⟩ := UniformContours.from_uniformized
    l.a.basis.separate m k l.a.primitives l.ex u l.H l.eh transport f high
  have rep : Deformed m.density x ‖h‖ := ⟨h,rfl,by linarith only [size],q,φ,real,same⟩
  have pos : 0 < ‖h‖ := by
    apply lt_of_le_of_ne (norm_nonneg h)
    intro e
    exact ne (UniformContours.origin l.a.basis.separate m k l.a.primitives l.ex u l.H x (e.symm ▸ rep))
  have small (z : Point) : ‖m.density.product.quadratic.bel h z‖ < 1 := (cap z).trans (by norm_num)
  obtain ⟨g⟩ := MarkedDisk.identify (B:=sharedBase D) (T:=T) (centralId D) a.base_forward
    φ o same m (a.frames s) (fun _ => rfl) h small real
  let z := a.trials s
  have loss : T.gap - (sharedBase D).gap ≤ -0.0648*‖h‖^2 :=
    z.a.monic_drop z.h z.sectors z.disks g.e T.centered T.charts
      (calculus_of_charts T.centered T.charts) g.curvature z.mean z.sob (a.frames s)
      m.density.product φ g.D g.read h small real pos size.le
  linarith only [loss, sq_pos_of_pos pos]

namespace PointwiseComparison

/-- The center and the competitor can be reoriented independently. -/
private theorem strict (s : CentralBasis D) (l : ClassicalPeriods)
    (ob : Crossing.OrdinaryProjection (chosen Quintic.base.moduli) (D Quintic.base.moduli).cover)
    (ot : Crossing.OrdinaryProjection (chosen x) (D x).cover)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover)
    (ne : x ≠ Quintic.base.moduli) (high : 3.838886 ≤ gapOf (familyOn D) x) :
    gapOf (familyOn D) x < gapOf (familyOn D) Quintic.base.moduli := by
  let E := borelDisks s.family
  have front : Crossing.Forward (sharedBase E).Y (sharedBase E).cover := by
    change Crossing.Forward (chosen Quintic.base.moduli) ((borelDisks s.family) Quintic.base.moduli).cover
    obtain ⟨r,_,hr⟩ := s.base_rotation
    rw [hr]
    exact (ob.forward (D Quintic.base.moduli).centered).turn r
  let a := metricOfForward (D:=E) front
  let d := (D x).framed
  let T : Crossing.Uniformized x :=
    ⟨chosen x,(chosen_spec x).1,d.ν,d.prob,d.cover,d.centered,d.charts⟩
  have tgt : Crossing.AlgebraicDisks T :=
    (D x).framed_forward (ot.forward (D x).centered)
  have exists_basis : Nonempty (DiskBasis (area T.ν) T.cover) := by
    change Nonempty (DiskBasis (area (D x).ν) (D x).framed.cover)
    obtain ⟨r,u,e⟩ := (D x).framed_rotation
    rw [e]
    exact ⟨v.orient u⟩
  obtain ⟨w⟩ := exists_basis
  have e : T.gap = gapOf (familyOn D) x := (D x).framed_gap
  have e₀ : (sharedBase E).gap = gapOf (familyOn D) Quintic.base.moduli :=
    (borelGap s.family _).trans (s.gap _)
  rw [← e, ← e₀]
  exact a.pointwise s.spectral l T (chosen_spec x).2 (D x).framed_meas tgt w ne (by rwa [e])

/-- Only the Bolza basis and one competitor's basis are required. Ordinary
projection on the competitor is used only in the high-gap regime. -/
theorem first_eigenvalue (s : CentralBasis D) (l : ClassicalPeriods) (x : Moduli)
    (ob : Crossing.OrdinaryProjection (chosen Quintic.base.moduli) (D Quintic.base.moduli).cover)
    (ot : 3.838886 ≤ gapOf (familyOn D) x →
      Crossing.OrdinaryProjection (chosen x) (D x).cover)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) := by
  have e : v.lam 0 = gapOf (familyOn D) x :=
    Crossing.DiskOps.first (M:=familyOn D x) v.spectralData
  rw [e,s.first]
  by_cases ne : x = Quintic.base.moduli
  · simp [ne]
  have h : gapOf (familyOn D) x < gapOf (familyOn D) Quintic.base.moduli := by
    rcases lt_or_ge (gapOf (familyOn D) x) 3.838886 with low|high
    · exact low.trans_le (s.first ▸ s.threshold)
    exact strict s l ob (ot high) v ne high
  exact ⟨h.le,iff_of_false h.ne ne⟩

end PointwiseComparison

/-- The pointwise version uses no choice of spectral data away from
the two classes in the statement. -/
theorem HodgeComparison.first_eigenvalue_at (s : CentralBasis D) (o : OrdinaryDisks D)
    (l : ClassicalPeriods) (x : Moduli)
    (v : DiskBasis (area (familyOn D x).ν) (familyOn D x).cover) :
    v.lam 0 ≤ s.basis.lam 0 ∧ (v.lam 0 = s.basis.lam 0 ↔ x = Quintic.base.moduli) :=
  PointwiseComparison.first_eigenvalue s l x (o _ (s.first ▸ s.threshold)) (o x) v

#print axioms SharedMetric.pointwise
#print axioms PointwiseComparison.first_eigenvalue
#print axioms HodgeComparison.first_eigenvalue_at
end
end Bolza.Geo
