import LBSection
import JMGeometric
/-! Inversion in the bent wall and reflection in the two diameters.
Their differential fixes the unit tangent and negates its quarter turn. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

def invCircle (h R : ℝ) (z : ℂ) := (h:ℂ) + (R:ℂ)^2 / (conj z - h)

def change (s : Wall) (z : ℂ) :=
  if s = 2 then invCircle ht geoRad z else ray s * conj z

def reflectDir (n : Bool) (d : ℂ) := if n then -d else d

theorem circle {R : ℝ} (h : ℝ) (r : R ≠ 0) {u : ℂ} (a : u * conj u = 1)
    (n : Bool) :
    let z := (h:ℂ) - R*u
    let d := Slice.rotate n * Complex.I * u
    invCircle h R z = z ∧ HasDerivAt (invCircle h R ∘ along z d) (reflectDir n d) 0 := by
  intro z d
  have rn : (R:ℂ) ≠ 0 := by exact_mod_cast r
  have un : conj u ≠ 0 := right_ne_zero_of_mul_eq_one a
  have p : conj z - h = -(R:ℂ) * conj u := by simp [z]
  have q : conj z - h ≠ 0 := by rw [p]; exact mul_ne_zero (neg_ne_zero.mpr rn) un
  constructor
  · rw [invCircle,p,show z = (h:ℂ)-R*u from rfl,sub_eq_add_neg,add_right_inj,
      div_eq_iff (mul_ne_zero (neg_ne_zero.mpr rn) un)]
    linear_combination -(R:ℂ)^2*a
  · have v := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0:ℝ) (Jet.affine z d)
    have v' : HasDerivAt (fun t => conj (along z d t) - h) (conj d) 0 :=
      v.sub_const _
    have b : conj (along z d 0) - h ≠ 0 := by simpa [along] using q
    have t := ((hasDerivAt_const (0:ℝ) ((R:ℂ)^2)).div v' b).const_add (h:ℂ)
    have e : (0 * (conj (along z d 0) - h) - (R:ℂ)^2 * conj d) /
        (conj (along z d 0) - h)^2 = reflectDir n d := by
      rw [div_eq_iff (pow_ne_zero _ b),zero_mul,show along z d 0 = z by simp [along],p]
      cases n <;> simp only [d,reflectDir,Slice.rotate,if_true,Bool.false_eq_true,if_false,
        map_mul,Complex.conj_I,map_one,one_mul] <;>
        first | linear_combination -(R:ℂ)^2*Complex.I*conj u*a
              | linear_combination (R:ℂ)^2*Complex.I^2*conj u*a
    rw [e] at t
    exact t

def phaseArc (y : ℝ) := Slice.spiral (-(Complex.I * angle)) y
theorem arc_unit (y : ℝ) : phaseArc y * conj (phaseArc y) = 1 := by
  have c : conj (Slice.center y) = Slice.center y := by simp [Slice.center,map_ofNat]
  simp only [phaseArc,Slice.spiral,← Complex.exp_conj,map_mul,map_neg,
    Complex.conj_I,Complex.conj_ofReal,c,← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring


theorem transport (s : Wall) (y : ℝ) (n : Bool) :
    change s (pt s y) = pt s y ∧
    HasDerivAt (change s ∘ along (pt s y) (unitDir s n y)) (reflectDir n (unitDir s n y)) 0 := by
  by_cases e : s = 2
  · subst s
    have hn : geoRad ≠ 0 := by linarith only [geoRadius.1]
    exact circle ht hn (arc_unit y) n
  · have r := Tiles.Atlas.line s e y
    have w : ray s * conj (unitDir s n y) = reflectDir n (unitDir s n y) := by
      cases n
      · have a : dir s y = Complex.I * unitDir s false y := by
          fin_cases s <;> simp [dir,unitDir,Slice.mirror,Slice.straight,Slice.line,Slice.rotate,mul_comm,
            Slice.circular,Slice.arc,← mul_assoc]
        have b := r.2
        rw [a,map_mul,Complex.conj_I,mul_left_comm,neg_mul,neg_inj] at b
        exact mul_left_cancel₀ Complex.I_ne_zero b
      · exact r.2
    simp only [change,if_neg e]
    refine ⟨r.1,?_⟩
    rw [← w,show change s = fun z => ray s * conj z by funext x; simp [change,e]]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (Jet.affine (pt s y) (unitDir s n y))).const_mul (ray s)

#print axioms transport
end Glass
end
end Klein.Stability

