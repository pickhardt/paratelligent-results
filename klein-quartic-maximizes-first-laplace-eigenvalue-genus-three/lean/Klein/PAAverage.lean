import NCHolomorphic
/-! A matrix coefficient average over the full group develops from
the values over one chamber. The sum is left unnormalized because
the seed is normalized in the real L² inner product. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Symmetry.Fano Symmetry.Projective
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 34000

private theorem cancelLabel (i j k : Symmetry.G) :
    relative (relative i j) (relative i k) = relative j k := by
  obtain ⟨x,hx⟩ := (relative (relative i j)).surjective (relative j k)
  have e : (ComplexColumn.item i).times (ComplexColumn.item x) = ComplexColumn.item k := by
    have w := times_relative (relative i j) x
    rw [hx] at w
    rw [← w,← times_assoc _ _ _ (named _) (named _) (named _),times_relative,times_relative]
  exact (congrArg (relative (relative i j)) (solve e)).trans hx

private theorem transposeEntry {t : Bool} (r : Symmetry.Six actual t) (k : Symmetry.G)
    (i j : SixIndex) : r.R k j i = r.R (relative k 0) i j := by
  have e := r.orthogonal 0 k i j
  change _ = r.R (relative 0 k) j i at e
  rw [start,Symmetry.dot_symm] at e
  exact e.symm.trans (r.orthogonal k 0 j i)

private theorem totalEntry {t : Bool} (r : Symmetry.Six actual t)
    (k l : Symmetry.G) (s i : SixIndex) :
    (∑ j, r.R (relative k l) j i * r.R l j s) = r.R k i s := by
  have e : relative (relative l 0) (relative (relative k l) 0) = k := by
    have w := cancelLabel k l k
    rw [unit] at w
    rw [w,cancelLabel,start]
  have u := r.orthogonal (relative l 0) (relative (relative k l) 0) s i
  change _ = r.R (relative (relative l 0) (relative (relative k l) 0)) i s at u
  rw [e,Symmetry.dot_symm] at u
  refine Eq.trans (sum_congr rfl fun j _ => ?_) u
  rw [transposeEntry r (relative k l),transposeEntry r l]

private def rightShift (h : Symmetry.G) : Equiv.Perm Symmetry.G :=
  Equiv.ofBijective (fun k => (relative k).symm h) (by
    apply Finite.injective_iff_bijective.mp
    intro i j e
    change (relative i).symm h = (relative j).symm h at e
    apply (column ((relative j).symm h)).1
    change relative i ((relative j).symm h) = relative j ((relative j).symm h)
    rw [Equiv.apply_symm_apply,← e,Equiv.apply_symm_apply])

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} (a : Triangulation H μ ν g)

def average (f : S → ℂ) (s i : SixIndex) (x : S) :=
  ∑ k, (six true).R k i s • f (a.move slides k x)

attribute [local instance] Atlas.Chamber.measurable

def initial (f : S → ℂ) (s j : SixIndex) (t : a.chamber.T) :=
  ∑ k, (six true).R k j s • f (a.chamber.cut.symm (k,t))

theorem reynolds (f : S → ℂ) (s i : SixIndex) :
    a.develop (six true) (a.initial f s) i = a.average f s i := by
  funext x
  simp only [develop,initial,Finset.smul_sum,smul_smul]
  rw [sum_comm,← Equiv.sum_comp (rightShift (a.chamber.cut x).1)]
  unfold average
  apply sum_congr rfl
  intro k _
  rw [← sum_smul]
  let l := rightShift (a.chamber.cut x).1 k
  have e : relative k l = (a.chamber.cut x).1 := Equiv.apply_symm_apply _ _
  have r := totalEntry (six true) k l s i
  rw [e] at r
  rw [r]
  rfl

#print axioms reynolds
end
end Klein.Stability.Tiles.Triangulation
