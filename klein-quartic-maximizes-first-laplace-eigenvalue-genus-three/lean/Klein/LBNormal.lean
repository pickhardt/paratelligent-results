import LBSlice
/-! # Directional derivative at a bank of the chamber -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


theorem power (z d : ℂ) (p : ℕ) :
    HasDerivAt (fun t => along z d t ^ p) ((p:ℂ) * d * z^(p-1)) 0 := by
  induction p with
  | zero => simpa using (hasDerivAt_const (0:ℝ) (1:ℂ))
  | succ n h =>
    have u := h.mul (Jet.affine z d)
    simp_rw [pow_succ (along z d _)]
    convert u using 1
    simp only [along,zero_smul,add_zero,Nat.cast_succ,Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ n =>
      simp only [pow_succ,Nat.succ_sub_one,Nat.cast_succ]
      ring


def unitDir (s : Wall) (b : Bool) (y : ℝ) := (Slice.mirror s b).d y
def read (s : Wall) (b : Bool) (y : ℝ) (i : Fin 8) := (Trial.trace s i b).field true y

variable (b : Bool)
theorem term_deriv (s : Wall) (y : ℝ) (i : Fin 8) (n a : ℕ) :
    HasDerivAt (fun t => term (along (pt s y) (unitDir s b y) t) i n a)
      ((Slice.mirror s b).modePair true
        (Trial.trace s i b).a (Trial.trace s i b).b n a y) 0 := by
  let z := pt s y
  let d := unitDir s b y
  let k := freq n + a
  have p := (power z d k).mul (power (conj z) (conj d) a)
  have q := (power (conj z) (conj d) k).mul (power z d a)
  have h := ((p.const_mul (exactAmplitude n * Trial.vector false i n)).add
    (q.const_mul (exactAmplitude n * Trial.vector true i n))).const_mul (coeff (freq n) a : ℂ)
  simp only [term,flip]
  convert h using 1
  simp only [Slice.modePair,Trial.trace,EdgeTrace.ofPhases,Slice.monomial,Slice.flip,
    if_true,(slice s y b).1,(slice s y b).2.1,(slice s y b).2.2,
    k,z,d,unitDir,along,zero_smul,add_zero]
  ring

theorem derivative (s : Wall) (y : ℝ) (i : Fin 8) :
    HasDerivAt (fun t => F (along (pt s y) (unitDir s b y) t) i) (read s b y i) 0 := by
  simp_rw [evaluate]
  change HasDerivAt _ (∑ n ∈ range 79, ∑ a ∈ range 51,
    (Slice.mirror s b).modePair true (Trial.trace s i b).a
      (Trial.trace s i b).b n a y) _
  exact HasDerivAt.sum (fun n _ => HasDerivAt.sum (fun a _ => term_deriv b s y i n a))

theorem normal (s : Wall) (y : ℝ) (i : Fin 8) :
    HasDerivAt (fun t => F (along (pt s y) (dir s y) t) i) (row s true y i) 0 :=
  derivative true s y i

#print axioms derivative
#print axioms normal

end
end Klein.Stability.Tiles.Atlas

