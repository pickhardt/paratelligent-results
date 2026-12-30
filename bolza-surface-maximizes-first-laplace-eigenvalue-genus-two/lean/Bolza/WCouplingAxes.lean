import MomentCovariance
import MomentSym
import MomentLift
import MomentPair

/-! # The odd mixed matrix is scalar

Contract each first gradient with its assigned auxiliary form. The
resulting three products transform as the odd deformation coordinates.
Two sign cancellations and two permutations suffice to evaluate all
entries of the integrated matrix. -/
namespace Bolza.Moment.Cross
open State MeasureTheory Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def aux (s : State) (i : Fin 3) := if i = 0 then s.left else if i = 1 then s.right else s.h 1
def term (s : State) (i j : Fin 3) := variation (s.minus i) (s.g j) (aux s j)

theorem fixed {s t : State} (h : Framed s t) (i j : Fin 3) : term s i j = term t i j := by
  have rot (a : ℂ) (ha : ‖a‖ = 1) (r : State) : term (turn a r) i j = term r i j := by
    have e : aux (turn a r) j = a*aux r j := by
      unfold aux
      split
      · simp only [left,turn,Complex.real_smul]; ring
      split
      · simp only [right,turn,Complex.real_smul]; ring
      rfl
    rw [term,e]
    exact var_turn a ha _ _ _
  obtain ⟨a,ha,rfl|rfl⟩ := h
  · exact rot _ ha _
  have e : aux (flip t) j = star (aux t j) := by
    unfold aux
    split
    · simp [left,State.flip,star_smul]
    split
    · simp [right,State.flip,star_smul]
    rfl
  rw [rot _ ha,term,e]
  exact var_flip _ _ _

private theorem vnegA (a b c : ℂ) : variation (-a) b c = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem vnegB (a b c : ℂ) : variation a (-b) c = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem vnegC (a b c : ℂ) : variation a b (-c) = -variation a b c := by
  simp only [variation,neg_mul,mul_neg,Complex.neg_re,neg_neg]

private theorem n20 : (2 : Fin 3) ≠ 0 := by decide
private theorem n21 : (2 : Fin 3) ≠ 1 := by decide

private theorem forms (s : State) :
    (act 2 s).left = -s.h 1 ∧ (act 2 s).right = -s.right ∧ (act 2 s).h 1 = -s.left := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · apply Complex.ext <;> norm_num [left,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).re) rt]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).im) rt]
  constructor
  · apply Complex.ext <;> norm_num [right,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).re) rt]
    · linarith only [congrArg (fun u : ℝ => u*(s.h 1).im) rt]
  · apply Complex.ext <;> norm_num [left,act,extra,n20,n21,e,Complex.smul_re,Complex.smul_im] <;> ring

private theorem last {a b c : ℂ} : ![a,b,c] 2 = c := rfl
private theorem flip01 (s : State) : term (act 0 s) 0 1 = -term s 0 1 := by
  norm_num [term,aux,act,vect,odd,extra,right,vnegB]
private theorem flip10 (s : State) : term (act 0 s) 1 0 = -term s 1 0 := by
  norm_num [term,aux,act,vect,odd,extra,left,vnegA]
private theorem flip12 (s : State) : term (act 0 s) 1 2 = -term s 1 2 := by
  norm_num [term,aux,act,vect,odd,extra,last,n20,n21,vnegA]
private theorem flip21 (s : State) : term (act 0 s) 2 1 = -term s 2 1 := by
  norm_num [term,aux,act,vect,odd,extra,last,right,vnegB]
private theorem swap02 (s : State) : term (act 1 s) 0 2 = -term s 1 2 := by
  norm_num [term,aux,act,vect,odd,extra,last,n20,n21,vnegC]
private theorem swap20 (s : State) : term (act 1 s) 2 0 = -term s 2 1 := by
  have a : (act 1 s).left = s.right := by norm_num [left,right,act,extra,neg_div]
  rw [term,aux,if_pos rfl,a]
  norm_num [term,aux,act,vect,odd,last,vnegA]
private theorem swap11 (s : State) : term (act 1 s) 0 0 = term s 1 1 := by
  have a : (act 1 s).left = s.right := by norm_num [left,right,act,extra,neg_div]
  rw [term,aux,if_pos rfl,a]
  norm_num [term,aux,act,vect,odd]
private theorem swap22 (s : State) : term (act 2 s) 0 0 = term s 2 2 := by
  rw [term,aux,if_pos rfl,(forms s).1]
  norm_num [term,aux,act,vect,odd,last,n20,n21,vnegB,vnegC]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {a : Frame μ} {f : X → State}
def M (μ : Measure X) (f : X → State) (i j : Fin 3) := ∫ x, term (f x) i j ∂μ

theorem scalar (h : Covariant a f) (i j : Fin 3) :
    M μ f i j = if i=j then (M μ f 0 0 + M μ f 1 1 + M μ f 2 2)/3 else 0 := by
  have eq (k i j : Fin 3) :
      (∫ x, term (act k (f x)) i j ∂μ) = M μ f i j := by
    refine Eq.trans (integral_congr_ae ?_) ((a.mp k).integral_comp' (fun x => term (f x) i j))
    filter_upwards [h k] with x hx
    exact (fixed hx i j).symm
  have e01 := eq 0 0 1
  have e10 := eq 0 1 0
  have e12 := eq 0 1 2
  have e21 := eq 0 2 1
  have e02 := eq 1 0 2
  have e20 := eq 1 2 0
  have e11 := eq 1 0 0
  have e22 := eq 2 0 0
  unfold M at *
  simp only [flip01,flip10,flip12,flip21,swap02,swap20,swap11,swap22,integral_neg]
    at e01 e10 e12 e21 e02 e20 e11 e22
  have ci : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have cj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ci with rfl|rfl|rfl <;> rcases cj with rfl|rfl|rfl <;> simp only [ite_true, if_true, ite_false, if_false, reduceCtorEq, n20, n21, show (0:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 0 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide] <;>
    linarith only [e01,e10,e12,e21,e02,e20,e11,e22]

#print axioms fixed
#print axioms scalar
end
end Bolza.Moment.Cross
