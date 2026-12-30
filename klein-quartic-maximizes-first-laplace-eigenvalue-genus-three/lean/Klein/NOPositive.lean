import NOSeed
/-! Normalize from one nonzero seed value. The disk estimate converts
zero area mass to pointwise vanishing, even on tile boundaries. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset MeasureTheory ComplexTest Symmetry
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} (a : Triangulation H μ ν g) {s : Bool}

attribute [local instance] Atlas.Chamber.measurable Atlas.Chamber.finite

variable (r : Six actual s) (v : SixIndex → a.chamber.T → ℂ)

def seedMass := ∫ x, ∑ j, ‖v j x‖^2 ∂a.chamber.area

variable [TopologicalSpace S] [CompactSpace S] [BorelSpace S]
    (cv : ∀ i, Continuous (a.develop r v i)) {d : Trivialization μ}
    (q : Generators d (a.develop r v))
include cv q in
theorem seed_positive (n : ∃ i x, v i x ≠ 0) : 0 < a.seedMass v := by
  by_contra! h
  have vanishes (i : SixIndex) (x : S) : a.develop r v i x = 0 := by
    have diff : Differential d.toDiskAtlas (a.develop r v i) := {
      q := q.q i
      holomorphic := q.holo i
      origin := fun x => by
        have e := q.change i x (z:=0) (by norm_num)
        simpa [Trivialization.read,Trivialization.factor,d.center,d.identity] using e.symm
      pullback := fun x z hz => by
        have e := congrArg norm (q.change i x z hz)
        simpa only [Trivialization.factor,Trivialization.read_norm,norm_mul,d.unit x z hz,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1-‖z‖^2)),one_mul] using e }
    have e : (∫ y, ‖a.develop r v i y‖^2 ∂μ) = (0:ℝ)^2 := by
      rw [show (0:ℝ)^2 = 0 by norm_num]
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      have m := a.seed_norm r v cv i
      simp only [productL,real_inner_self_eq_norm_sq] at m
      rw [m]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
    have b := (diff.centered (cv i) e x).bound (le_refl 0)
    exact norm_le_zero_iff.mp (by simpa using b)

  obtain ⟨i,x,nx⟩ := n
  have w (k : Symmetry.G) : ∑ j, r.R k j i • v j x = 0 := by
    simpa only [develop,MeasurableEquiv.apply_symm_apply] using vanishes i (a.chamber.cut.symm (k,x))
  have p := fiber_sum r (fun j => v j x) i
  simp only [w,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at p
  have lo := single_le_sum (f:=fun j => ‖v j x‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have ux := lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nx)) lo
  exact (mul_pos (by norm_num : (0:ℝ)<56) ux).ne p

#print axioms seed_positive
end
end Klein.Stability.Tiles.Triangulation
