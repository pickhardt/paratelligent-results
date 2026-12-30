import RSpan
import RPrimitive
import IAllPeriods
import NPeriodSeparate

/-! # From the path pairing to arbitrary period vectors

The primitive law evaluates the chosen loops against the two elementary
forms. Separation of integral classes identifies their coordinates with
the four standard basis vectors. Consequently the periods on these
loops determine every period vector. To pass from numerator functions
to first-kind differentials we need equality only on the ordinary locus,
since the exceptional fibers lie over finitely many points.
-/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 970000
set_option maxRecDepth 15000

variable {c : IntegralHomology} {paths : ∀ q, Paths q} {q : Quintic}
    {F G : Diff} {z w : Ambient}

theorem Natural.Primitives.basis_of_pairing (pr : Natural.Primitives c paths)
    (pair : (paths q).Pairing) (j : Fin 4) :
    c.read q (q.loop ((paths q).x j) ((paths q).y j)) = Pi.single j 1 := by
  apply pair.integral_separate
  intro a b
  dsimp only
  rw [pr.integrate q _ (q.linear_first a b) _ _ ((paths q).regular j)]
  simp [Pi.single_apply,Paths.period]

theorem PeriodVector.unique_of_pairing (pr : Natural.Primitives c paths)
    (pair : (paths q).Pairing) (hz : PeriodVector c q F z) (hw : PeriodVector c q F w) :
    z = w := by
  funext j
  have e := (hz _ _ ((paths q).regular j)).trans (hw _ _ ((paths q).regular j)).symm
  rw [pr.basis_of_pairing pair j] at e
  simpa [Pi.single_apply] using e

private theorem representative
    (span : ∀ f : Diff, FirstForm f → ∃ a b : ℂ, ∀ x y : ℂ,
      y^2 = PeriodSym.Curve.P x → y ≠ 0 → f x y = (a + b*x)/y)
    (hf : FirstOn q F) : ∃ f, q.FirstKind f ∧
      ∀ x y : ℂ, y^2 = q.f x → y ≠ 0 → F x y = SheetPair.form f x y := by
  rcases hf with ⟨f,h,rfl⟩ | ⟨rfl,h⟩
  · exact ⟨f,h,fun _ _ _ _ => rfl⟩
  obtain ⟨a,b,eq⟩ := span _ h
  exact ⟨_,Quintic.base.linear_first a b,eq⟩

theorem PeriodVector.congr_ordinary (hz : PeriodVector c q F z)
    (e : ∀ x y : ℂ, y^2 = q.f x → y ≠ 0 → F x y = G x y) :
    PeriodVector c q G z := by
  intro x y r
  refine (hz _ _ r).trans (setIntegral_congr_fun measurableSet_Ioc ?_)
  intro t ht
  have u := Set.Ioc_subset_Icc_self ht
  exact congrArg (deriv x t * ·) (e _ _ (r.onCurve t u) (r.nonzero t u))

theorem SheetPair.Relation.congr_ordinary {F' G' : Diff}
    (h : SheetPair.Relation q.f F' G' z w)
    (e : ∀ x y : ℂ, y^2 = q.f x → y ≠ 0 → F x y = F' x y)
    (d : ∀ x y : ℂ, y^2 = q.f x → y ≠ 0 → G x y = G' x y) :
    SheetPair.Relation q.f F G z w := by
  have away : ∀ᵐ x : ℂ, q.f x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (q.horner.count q.simple).1.measure_zero (volume : Measure ℂ)
  intro a
  have eq : SheetPair.density q.f F G a =ᵐ[volume] SheetPair.density q.f F' G' a := by
    filter_upwards [away] with x hx
    have pos := SheetPair.root_sq q.f x
    have neg : (-SheetPair.root q.f x)^2 = q.f x := by rw [neg_sq,pos]
    have nz : SheetPair.root q.f x ≠ 0 := by
      intro r
      exact hx (by rw [← pos,r]; norm_num)
    rw [SheetPair.density,SheetPair.density,e _ _ pos nz,d _ _ pos nz,
      e _ _ neg (neg_ne_zero.mpr nz),d _ _ neg (neg_ne_zero.mpr nz)]
  exact ⟨(h a).1.congr eq.symm,(h a).2.trans (integral_congr_ae eq.symm)⟩

theorem pairing_of_span (pr : Natural.Primitives c paths)
    (pair : ∀ q, (paths q).Pairing)
    (span : ∀ f : PC.Bilinear.Diff, FirstForm f → ∃ a b : ℂ, ∀ x y : ℂ,
      y^2 = PeriodSym.Curve.P x → y ≠ 0 → f x y = (a + b*x)/y) : PeriodPairing c := by
  intro p A B s t ha hb hs ht
  obtain ⟨f,hf,ef⟩ := representative span ha
  obtain ⟨g,hg,eg⟩ := representative span hb
  rw [PeriodVector.unique_of_pairing pr (pair p) (hs.congr_ordinary ef) (pr.vector p f hf),
    PeriodVector.unique_of_pairing pr (pair p) (ht.congr_ordinary eg) (pr.vector p g hg)]
  exact SheetPair.Relation.congr_ordinary (q:=p) (pair p f g hf hg) ef eg

#print axioms Natural.Primitives.basis_of_pairing
#print axioms PeriodVector.unique_of_pairing
#print axioms pairing_of_span
end
end Bolza.Geo
