import LBUnitary
import JBCartesian

/-! # Real slices of the reflected analytic extensions -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def pt (s : Wall) (y : ℝ) := (Slice.mirror s true).z y
def dir (s : Wall) (y : ℝ) := (Slice.mirror s true).d y

theorem slice (s : Wall) (y : ℝ) (b : Bool) :
    (Slice.mirror s b).z y = pt s y ∧ (Slice.mirror s b).w y = conj (pt s y) ∧
    (Slice.mirror s b).e y = conj ((Slice.mirror s b).d y) := by
  fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.circular,Slice.arc,Slice.line,pt,
    Slice.spiral,Slice.center,← Complex.exp_conj,map_ofNat]

def along (z d : ℂ) (t : ℝ) := z + t • d
theorem flip (z d : ℂ) (t : ℝ) : conj (along z d t) = along (conj z) (conj d) t := by
  simp [along,Complex.real_smul]

def row (s : Wall) (b : Bool) (y : ℝ) : Vec :=
  (WithLp.equiv 2 _).symm fun j => (Trial.trace s j.val b).field b y

def term (z : ℂ) (i : Fin 8) (n a : ℕ) :=
  (coeff (freq n) a:ℂ) *
    (exactAmplitude n * Trial.vector false i n * (z^(freq n+a)*conj z^a)
    + exactAmplitude n * Trial.vector true i n * (conj z^(freq n+a)*z^a))

theorem evaluate (z : ℂ) (i : Fin 8) :
    F z i = ∑ n ∈ range 79, ∑ a ∈ range 51, term z i n a := by
  let πi : Vec →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : Fin 8 => ℂ) i
  change πi (F z) = _
  simp only [F,poly,map_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro a _
  rw [Jet.val,Jet.val]
  change (coeff (freq n) a:ℂ) * (exactAmplitude n *
    (z^(freq n+a) * conj z^a * Trial.vector false i n +
    z^a * conj z^(freq n+a) * Trial.vector true i n)) = _
  unfold term
  ring

theorem value (s : Wall) (y : ℝ) : row s false y = F (pt s y) := by
  ext i
  rw [evaluate]
  change (Trial.trace s i false).field false y = _
  simp only [Trial.trace,EdgeTrace.field,EdgeTrace.ofPhases,Slice.component,Slice.modePair,
    Slice.monomial,Slice.flip,Bool.false_eq_true,if_false,(slice s y false).1,
    (slice s y false).2.1,term]

#print axioms value

end
end Klein.Stability.Tiles.Atlas

