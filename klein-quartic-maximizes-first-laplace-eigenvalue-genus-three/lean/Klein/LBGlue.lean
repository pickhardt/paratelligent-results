import LBRay
import LBNormal

/-! # Radial trace identities, with the normal orientation reversed -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def lineUnit (s : Wall) := geoPhase (if s=0 then t₀ else 0)

theorem identify (s : Wall) (hs : s ≠ 2) : ray s = lineUnit s ^ 2 := by
  fin_cases s
  · have t : ζ * geoPhase t₀ ^ 2 = 1 := by
      rw [ζ,parameters,geoPhase,geoPhase,← Complex.exp_nat_mul,← Complex.exp_add]
      push_cast
      rw [show -(2*(t₀:ℂ))*Complex.I+2*((t₀:ℂ)*Complex.I)=0 by ring,Complex.exp_zero]
    have hz : ζ ≠ 0 := by rw [ζ,parameters,geoPhase];exact Complex.exp_ne_zero _
    change ζ ^ 6 = geoPhase t₀ ^ 2
    apply mul_left_cancel₀ hz
    rw [t,←pow_succ',order7]
  · simp [ray,u,lineUnit,geoPhase]
  · exact (hs rfl).elim

theorem line (s : Wall) (hs : s ≠ 2) (y : ℝ) :
    ray s * conj (pt s y) = pt s y ∧ ray s * conj (dir s y) = -dir s y := by
  rw [identify s hs]
  have q : lineUnit s * conj (lineUnit s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,lineUnit,norm_geoPhase]
    simp
  have h : pt s y = lineUnit s * ((if s=0 then edgeQ else edgeP:ℝ):ℂ) * Slice.center y ∧
      dir s y = Complex.I * lineUnit s := by
    fin_cases s
    · simp [pt,dir,lineUnit,Slice.mirror,Slice.straight,Slice.line,Slice.rotate,mul_comm]
    · simp [pt,dir,lineUnit,Slice.mirror,Slice.straight,Slice.line,Slice.rotate,mul_comm]
    · exact (hs rfl).elim
  rw [h.1,h.2,map_mul,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I,
    show conj (Slice.center y) = Slice.center y from by simp [Slice.center,map_ofNat]]
  constructor
  · linear_combination (lineUnit s * ((if s=0 then edgeQ else edgeP:ℝ):ℂ) * Slice.center y) * q
  · linear_combination (-lineUnit s * Complex.I) * q

theorem reflected (s : Wall) (hs : s ≠ 2) (y : ℝ) (i : Fin 8) :
    row s true y (perm _ (wall s) i) = -row s true y i := by
  let j := perm _ (wall s) i
  have k := line s hs y
  have N := normal s y i
  have a : (fun t => F (along (pt s y) (dir s y) t) j) =
      (fun t : ℝ => F (along (pt s y) (dir s y) (-t)) i) := by
    funext t
    have r := radial s hs i (along (pt s y) (dir s y) (-t))
    rw [flip,along,Complex.real_smul,mul_add,k.1,mul_left_comm _ ((↑(-t)):ℂ),k.2,
      Complex.ofReal_neg,neg_mul_neg,← Complex.real_smul] at r
    exact r
  have b := normal s y j
  rw [a] at b
  have d := (by simpa only [neg_zero] using N :
    HasDerivAt (fun t => F (along (pt s y) (dir s y) t) i) (row s true y i) (-(0:ℝ)))
  have e := d.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simpa only [Function.comp_def,neg_smul,one_smul] using b.unique e

theorem glue (s : Wall) (hs : s ≠ 2) (y : ℝ) (b : Bool) :
    U (side s) (wall s) (row s b y) = if b then -row s b y else row s b y := by
  ext j
  obtain ⟨i,rfl⟩ := (perm _ (wall s)).surjective j
  rw [move,(congruences s hs i 0).1,pow_zero,one_mul]
  cases b
  · have r := radial s hs i (pt s y)
    rw [(line s hs y).1] at r
    rw [value]
    exact r.symm
  · simp only [if_true,PiLp.neg_apply,reflected s hs,neg_neg]

#print axioms glue

end
end Klein.Stability.Tiles.Atlas

