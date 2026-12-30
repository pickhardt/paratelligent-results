import RLiEntire
import RLiTests

/-! # Two test differentials suffice for the quintic pairing

The first-kind classification is independent of the period comparison.
The branch values do not affect periods on regular loops or the density
of the pairing on the two sheets.
-/
namespace Bolza.Geo.Paths
open MeasureTheory PeriodHodge SheetPair
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {q : Quintic} (p : Paths q)

theorem span_regular (f : ℂ → ℂ) (hf : q.FirstKind f) :
    ∃ c d : ℂ, (∀ z : ℂ, q.f z ≠ 0 → f z = c + d*z) ∧
      p.period f = p.period (fun x => c+d*x) := by
  obtain ⟨c,d,e⟩ := hf.linear
  refine ⟨c,d,e,?_⟩
  funext i
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have mem := Set.Ioc_subset_Icc_self ht
  have nz : q.f (p.x i t) ≠ 0 := by
    rw [← (p.regular i).onCurve _ mem]
    exact pow_ne_zero _ ((p.regular i).nonzero _ mem)
  exact congrArg (fun u => deriv (p.x i) t * u / p.y i t) (e _ nz)

private theorem period_affine (a b : ℂ) :
    p.period (fun x => a+b*x) = a • p.period (fun _ => 1) + b • p.period id := by
  have u : q.FirstKind (fun _ => 1) := by simpa using q.monomial_first 0
  have v : q.FirstKind id := by simpa [id_def] using q.monomial_first 1
  have e : (fun x : ℂ => a+b*x) = a • (fun _ : ℂ => (1:ℂ)) + b • (id : ℂ → ℂ) := by
    funext x
    simp
  rw [e,p.period_add (u.smul _) (v.smul _),p.period_smul,p.period_smul]

def MonicPairing : Prop := ∀ i j : Fin 2,
  SheetPair.Relation q.f (form (fun z => z^i.val)) (form (fun z => z^j.val))
    (p.period (fun z => z^i.val)) (p.period (fun z => z^j.val))

variable {p}

theorem Pairing.monic (h : p.Pairing) : p.MonicPairing :=
  fun i j => h _ _ (q.monomial_first i) (q.monomial_first j)

theorem MonicPairing.full (h : p.MonicPairing) : p.Pairing := by
  intro f g hf hg
  obtain ⟨a,b,ef,v⟩ := p.span_regular f hf
  obtain ⟨c,d,eg,w⟩ := p.span_regular g hg
  rw [v,w,p.period_affine,p.period_affine]
  refine change_on_roots (f := fun z => a+b*z) (g := fun z => c+d*z) ?_
    (fun z hz => (ef z hz).symm) (fun z hz => (eg z hz).symm)
  apply elementary_left
  · apply elementary_right
    · simpa using h 0 0
    · simpa [id_def] using h 0 1
  · apply elementary_right
    · simpa [id_def] using h 1 0
    · simpa [id_def] using h 1 1

#print axioms span_regular
#print axioms Pairing.monic
#print axioms MonicPairing.full
end
end Bolza.Geo.Paths
