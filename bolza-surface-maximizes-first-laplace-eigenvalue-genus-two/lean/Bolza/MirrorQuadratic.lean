import RadialQ
import MirrorQuadraticReplay
import MirrorComputeSeries

/-! Pulling the three holomorphic fields across each overlap mirror.
The square of the derivative is formed by two Cauchy squarings.
At the reflected point the output coefficients are conjugated, with
the factor (−1)^k and the component action (q₃,−q₂,q₁). -/
namespace Bolza.Mirror.Q
noncomputable section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def decimal (a : ℤ) := (a:ℝ) / (10^27 : ℕ)

def block (f : ℕ → ℂ) : ℕ → List ℤ → ℂ
  | _, [] => 0
  | m, a::t => (decimal a:ℂ) * f m + block f (m+8) t

def component (f : ℕ → ℂ) (i : ℕ) : ℂ :=
  let a := block f 0 qa
  let b := block f 4 qb
  if i=0 then a+b else if i=1 then -Complex.I*(a-b) else block f 2 qc

theorem block_has {g : ℕ → C} {f : ℕ → ℂ} (h : ∀ m, (g m).Has (f m))
    (m : ℕ) (s : List ℤ) : (blockB g m s).Has (block f m s) := by
  induction s generalizing m with
  | nil => exact C.zero_has
  | cons a s ih =>
    exact ((I.rat_has a (10^27)).ofI.mul (h m)).add (ih _)

theorem comp_has {g : ℕ → C} {f : ℕ → ℂ} (h : ∀ m, (g m).Has (f m))
    (i : ℕ) : (compB g i).Has (component f i) := by
  simp only [compB,component]
  split
  · exact (block_has h 0 qa).add (block_has h 4 qb)
  · split
    · exact C.imag_has.neg.mul ((block_has h 0 qa).sub (block_has h 4 qb))
    · exact block_has h 2 qc

def raw (j i : ℕ) : T := fun k => component (fun m => power j m k) i

def jac (j : ℕ) : T :=
  let u := mulSeries (unitSeries j) (unitSeries j)
  let d := 1 - p*p
  fun k => ((d*d:ℝ):ℂ) * mulSeries u u k

def pulled (j i : ℕ) : T := mulSeries (raw j i) (jac j)

def D (j i k : ℕ) : ℂ :=
  let a := pulled j i k
  let b := star (pulled j (2-i) k)
  a - (-1)^k * (if i=1 then -b else b)

theorem jac_has (j : ℕ) : Tracks (jacB j) (jac j) := by
  have ht := mul_has (inv_has j) (inv_has j)
  have d := I.one_has.sub (p_has.mul p_has)
  intro k
  simp only [jacB,tab_get]
  exact (d.mul d).ofI.mul (mul_has ht ht k)

theorem pulled_has (j i : ℕ) : Tracks ((qB j).get i) (pulled j i) := by
  simp only [qB,tab_get,pulled]
  apply mul_has _ (jac_has j)
  intro k
  rw [tab_get]
  exact comp_has (fun m => powers_has j m k) i

theorem diff_has (j i k : ℕ) : (diffB (qB j) i k).Has (D j i k) := by
  have h := (pulled_has j (2-i) k).conj
  simp only [diffB,D]
  apply (pulled_has j i k).sub
  apply (powC_has C.one_has.neg k).mul
  split
  · exact h.neg
  · exact h

def cost (j i : ℕ) := (∑ k ∈ range 56, ‖D j i k‖ * radius j ^ k) / 4 + 1/10^18

theorem budget_has (j : ℕ) :
    (budgetB j).Has (∑ i ∈ range 3, cost j i) := by
  have four : (I.ofInt 4).Has 4 := by simpa using I.ofInt_has 4
  have tail : (I.rat 1 (10^18)).Has (1/10^18) := by
    convert I.rat_has 1 (10^18) using 1 <;> norm_num
  unfold budgetB
  apply totalI
  intro i
  unfold cost
  simp only [tab_get]
  apply I.Has.add _ tail
  apply I.Has.div _ four
  exact totalI 56 fun k => (diff_has j i k).bound.mul (powI_has (radius_has j) k)

theorem finite (j : ℕ) (hj : j < 4) :
    (∑ i ∈ range 3, ((∑ k ∈ range 56, ‖D j i k‖ * radius j ^ k) / 4 + 1/10^18)) ≤
       1/10^11 := by
  have rhs : (I.rat 1 (10^11)).Has (1/10^11) := by
    convert I.rat_has 1 (10^11) using 1 <;> norm_num
  exact (budget_has j).le rhs (List.all_eq_true.mp checked _ (List.mem_range.mpr hj))

#print axioms budget_has
#print axioms finite
end
end Bolza.Mirror.Q


/-! Identification of the integer blocks with the three radial polynomials. -/
namespace Bolza.Mirror.Q
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem block_eval (z : ℂ) (m : ℕ) (s : List ℤ) :
    block (fun n => z^n) m s = z^m * Radial.series (z^8) (s.map decimal) := by
  induction s generalizing m with
  | nil => simp [block,Radial.series]
  | cons a s ih =>
    rw [block,ih,pow_add,List.map_cons,Radial.series]
    ring

private theorem digitsA :
    qa.map decimal = 0.094491118252306806803629134::Radial.tailA := by
  norm_num [qa,decimal,Radial.tailA]
private theorem digitsB :
    qb.map decimal = (-0.92298095918613920729218116)::Radial.tailB := by
  norm_num [qb,decimal,Radial.tailB]
private theorem digitsC :
    qc.map decimal = 0.59063864742864263005160647::Radial.tailC := by
  norm_num [qc,decimal,Radial.tailC]

theorem component_eval (z : ℂ) (i : ℕ) :
    component (fun n => z^n) i =
      if i=0 then Radial.q₁ z else if i=1 then Radial.q₂ z else Radial.q₃ z := by
  simp only [component,block_eval,digitsA,digitsB,digitsC,pow_zero,one_mul] <;> rfl

#print axioms component_eval
end
end Bolza.Mirror.Q
