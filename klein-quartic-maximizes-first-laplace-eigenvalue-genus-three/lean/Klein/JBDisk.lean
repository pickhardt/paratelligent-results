import JBModes

/-! # Full polar expansion of the Cartesian finite column

The construction has no spectral, analytic or geometric hypotheses.
Every admissible polar point produces a disk with the certified real
densities of the value and the two first derivatives. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

namespace Cartesian
variable (z : ℂ) (u : Jet → ℂ) (a : ℕ)
def plus (n : ℕ) := (coeff n a:ℂ) * u (Jet.mon z (n+a) a)
def minus (n : ℕ) := (coeff n a:ℂ) * u (Jet.mon z a (n+a))
def raw (i : ℕ) := (coeff (freq i) a:ℂ) • combine i
    (u (Jet.mon z (freq i+a) a)) (u (Jet.mon z a (freq i+a)))
def signed (i : ℕ) := (coeff (mdeg i) a:ℂ) •
    u (Jet.mon z (up i a) (down i a)) • fourier.V i

theorem split_raw (i : ℕ) :
    raw z u a i = plus z u a (freq i) • A false i + minus z u a (freq i) • A true i := by
  unfold raw plus minus combine A
  module

theorem double (n : ℕ) (hn : n ≤ 68) :
    raw z u a (firstMode n) + (if n%7=0 then raw z u a (firstMode n + 1) else 0) =
    plus z u a n • joined false n + minus z u a n • joined true n := by
  have hf : freq (firstMode n) = n := by rw [freq,(location ⟨n,by omega⟩).1]
  rw [split_raw,hf,joined,joined]
  by_cases d : n%7=0
  · have hq : freq (firstMode n+1) = n := by rw [freq,(location ⟨n,by omega⟩).2 d]
    simp only [if_pos d,split_raw,hq,smul_add]
    abel
  · simp only [if_neg d,add_zero]

theorem positive (n : ℕ) : signed z u a (68+n) = plus z u a n • fourier.V (68+n) := by
  rw [signed,plus,smul_smul,
    show mdeg (68+n) = n by unfold mdeg freqZ; omega,
    show up (68+n) a = n+a by unfold up freqZ; omega,
    show down (68+n) a = a by unfold down freqZ; omega]

theorem negative (n : ℕ) (hn : n ≤ 68) :
    signed z u a (68-n) = minus z u a n • fourier.V (68-n) := by
  rw [signed,minus,smul_smul,
    show mdeg (68-n) = n by unfold mdeg freqZ; omega,
    show up (68-n) a = a by unfold up freqZ; omega,
    show down (68-n) a = n+a by unfold down freqZ; omega]

theorem eq : (∑ i ∈ range 79, raw z u a i) = ∑ i ∈ range 137, signed z u a i := by
  apply equalSums
  · have p := double z u a 0 (by decide)
    have q := positive z u a 0
    have h : minus z u a 0 = plus z u a 0 := by simp [minus,plus]
    rw [h,← smul_add,paired_zero] at p
    exact p.trans q.symm
  · intro n hp hn
    rw [double z u a n hn,paired_pos n hp hn,paired_pos n hp hn,
      positive,negative z u a n hn]
    rfl
end Cartesian

theorem regroup : Regroup fourier := by
  intro z u
  rw [poly,sum_comm,sum_comm (s:=range 137)]
  exact sum_congr rfl (fun a _ => Cartesian.eq z u a)

/-- Chart of the actual 79-mode polynomial at any polar point. -/
def chart (x : Point) : Disk := regroup.disk x

theorem value_eq (x : Point) : ‖F (diskCoord x)‖^2 = KDensity.value x :=
  (chart x).mass

theorem energy_eq (x : Point) : gradient (diskCoord x) = KDensity.energy x :=
  (grad_eq _).symm.trans (chart x).energy

#print axioms chart
#print axioms value_eq
#print axioms energy_eq
end
end Klein.Stability.Tiles
