import MirrorMathSeries
import MirrorMathPower
import MirrorComputeField

/-! Reconstruction of diagonal power series, including conjugation
and reflection in the imaginary axis. -/
namespace Bolza.Mirror
noncomputable section
open Finset Radial.Mirror
set_option maxHeartbeats 1800000

def BiRep (a : ℕ → ℕ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 66/100 → HasSum (diagonal (term a z (star z))) (f z)

variable {a b : ℕ → ℕ → ℂ} {f g : ℂ → ℂ}

theorem Rep.pair {u v : ℕ → ℂ} (h : Rep u f) (k : Rep v g) :
    BiRep (fun i j => u i * star (v j)) (fun z => f z * star (g z)) := by
  intro z hz
  obtain ⟨s,t⟩ := h z hz
  obtain ⟨s',t'⟩ := k z hz
  have ss : Summable (fun i => ‖star (v i * z^i)‖) := by simpa using s'
  have H := hasSum_sum_range_mul_of_summable_norm s ss
  rw [t.tsum_eq,t'.star.tsum_eq] at H
  apply H.congr_fun
  intro n
  apply sum_congr rfl
  intro i _
  simp only [term,star_mul,star_pow]
  ring

theorem BiRep.add (h : BiRep a f) (t : BiRep b g) :
    BiRep (fun i j => a i j + b i j) (fun z => f z + g z) := by
  intro z hz
  apply ((h z hz).add (t z hz)).congr_fun
  intro n
  simp only [diagonal,term,add_mul,sum_add_distrib]

theorem BiRep.sub (h : BiRep a f) (t : BiRep b g) :
    BiRep (fun i j => a i j - b i j) (fun z => f z - g z) := by
  intro z hz
  apply ((h z hz).sub (t z hz)).congr_fun
  intro n
  simp only [diagonal,term,sub_mul,sum_sub_distrib]

theorem BiRep.neg (h : BiRep a f) :
    BiRep (fun i j => -a i j) (fun z => -f z) := by
  intro z hz
  apply (h z hz).neg.congr_fun
  intro n
  simp only [diagonal,term,neg_mul,sum_neg_distrib]

theorem BiRep.scale (h : BiRep a f) (c : ℂ) :
    BiRep (fun i j => c * a i j) (fun z => c * f z) := by
  intro z hz
  apply ((h z hz).mul_left c).congr_fun
  intro n
  simp only [diagonal,term,mul_assoc,mul_sum]

theorem BiRep.sum {α : Type} {A : α → ℕ → ℕ → ℂ} {F : α → ℂ → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, BiRep (A i) (F i)) :
    BiRep (fun k l => ∑ i ∈ s, A i k l) (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z _
    simp only [sum_empty]
    apply (show HasSum (fun _ : ℕ => (0:ℂ)) 0 from hasSum_zero).congr_fun
    intro n
    simp [diagonal,term]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih (fun a ha => h a (mem_insert_of_mem ha)))

private theorem rev (n : ℕ) (u : ℕ → ℕ → ℂ) : diagonal (fun i j => u j i) n = diagonal u n := by
  unfold diagonal
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.add_sub_cancel,show n-(n-i) = i by omega]

theorem BiRep.adj (h : BiRep a f) :
    BiRep (fun i j => star (a j i)) (fun z => star (f z)) := by
  intro z hz
  apply (h z hz).star.congr_fun
  intro n
  rw [← rev]
  simp only [diagonal,term,star_sum,star_mul,star_pow,star_star]
  apply sum_congr rfl
  intro i _
  ring

theorem BiRep.reflect (h : BiRep a f) :
    BiRep (fun i j => if (i+j)%2 = 0 then a j i else -a j i) (fun z => f (-star z)) := by
  intro z hz
  apply (h (-star z) (by simpa using hz)).congr_fun
  intro n
  rw [← rev]
  apply sum_congr rfl
  intro i _
  simp only [term,star_neg,star_star]
  simp only [neg_eq_neg_one_mul (star z),neg_eq_neg_one_mul z,mul_pow]
  have eq (k l : ℕ) : (if (k+l)%2 = 0 then a l k else -a l k) =
      (-1:ℂ)^k * (-1:ℂ)^l * a l k := by
    rw [← pow_add]
    by_cases e : (k+l)%2 = 0
    · rw [if_pos e,(Nat.even_iff.mpr e).neg_one_pow,one_mul]
    · have p : Odd (k+l) := Nat.odd_iff.mpr (by omega)
      rw [if_neg e,p.neg_one_pow,neg_one_mul]
  rw [eq]
  ring

#print axioms BiRep.reflect
end
end Bolza.Mirror

/-! The finite radial polynomials in the two overlapping coordinate
charts. The matrix D is the full Taylor expansion of the difference. -/
namespace Bolza.Mirror
open Radial Finset
noncomputable section
set_option maxHeartbeats 2200000

def discrepancy (j i : ℕ) (v : ℂ) : ℂ :=
  channel i (chart j v) - rotated (fun q => channel q (chart j (-star v))) i

private theorem stage_rep_aux (j : ℕ) (hj : j < 4) (lam : ℤ) (r : Option ℕ) (n : ℕ)
    (L : List (ℕ × ℤ)) :
    Rep (fun k => (L.map (factor j lam r n k)).sum)
      (fun z => (L.map (blockValue lam r n (chart j z))).sum) := by
  induction L with
  | nil =>
    intro z _
    simp only [List.map_nil,List.sum_nil,zero_mul,norm_zero]
    exact ⟨summable_zero,hasSum_zero⟩
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((power_rep j hj (n+a.1)).scale (((coeff lam a.1 a.2 n / 2 : ℝ) : ℂ) *
      phase r a.1)).add ih

theorem stage_rep (j : ℕ) (hj : j < 4) (i n : ℕ) :
    Rep (fun k => stage j i k n) (fun z => mode i n (chart j z)) :=
  stage_rep_aux j hj (input i).1 (input i).2.1 n (input i).2.2

theorem initial_rep (j : ℕ) (hj : j < 4) (i : ℕ) :
    BiRep (initial j i) (fun z => complexPart i (chart j z)) :=
  BiRep.sum (A:=fun n k l => stage j i k n * star (power j n l))
    (F:=fun n z => mode i n (chart j z) * star (chart j z ^ n)) (range 25)
    (fun n _ => (stage_rep j hj i n).pair (power_rep j hj n))

theorem channel_rep (j : ℕ) (hj : j < 4) (i : ℕ) :
    BiRep (hermitian j i) (fun z => channel i (chart j z)) :=
  (initial_rep j hj i).add (initial_rep j hj i).adj

theorem rotated_rep (j : ℕ) (hj : j < 4) (i : ℕ) :
    BiRep (fun k l => rotated (fun q => hermitian j q k l) i)
      (fun z => rotated (fun q => channel q (chart j z)) i) := by
  have h := channel_rep j hj
  match i with
  | 0 => exact (h 2).neg
  | 1 => exact h 1
  | 2 => exact (h 0).neg
  | 3 => exact ((h 3).scale ct).add ((h 5).scale st)
  | 4 => exact ((h 4).scale st).add ((h 6).scale ct)
  | 5 => exact ((h 3).scale st).sub ((h 5).scale ct)
  | 6 => exact ((h 4).scale ct).sub ((h 6).scale st)
  | 7 => exact ((h 7).scale half).neg.add ((h 8).scale third)
  | _+8 => exact ((h 7).scale third).add ((h 8).scale half)

theorem discrepancy_rep (j : ℕ) (hj : j < 4) (i : ℕ) :
    BiRep (D j i) (discrepancy j i) :=
  (channel_rep j hj i).sub (rotated_rep j hj i).reflect

#print axioms discrepancy_rep
end
end Bolza.Mirror

/-! Transfer of the two absolute budgets to the value and the real
directional derivative. The derivative direction may vary with the channel. -/
namespace Bolza.Mirror
open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

theorem BiRep.estimates {A : ℕ → ℕ → ℂ} {f : ℂ → ℂ}
    (h : BiRep A f) (ha : Radial.Mirror.Bound A) {r : ℝ} (hr : r < 18/100)
    {z u : ℂ} (hz : ‖z‖ ≤ r) (hu : ‖u‖ ≤ 1) :
    ‖f z‖ ≤ Radial.Mirror.square (Radial.Mirror.valWeight A r) + 1/10^18 ∧
    DifferentiableAt ℝ (fun s : ℝ => f (z+(s:ℂ)*u)) 0 ∧
    ‖deriv (fun s : ℝ => f (z+(s:ℂ)*u)) 0‖ ≤
      Radial.Mirror.square (Radial.Mirror.gradWeight A r) + 1/10^18 := by
  have hc : ‖star z‖ ≤ r := by simpa using hz
  have rt := Radial.Mirror.derivative ha hr hz hc hu (show ‖star u‖ ≤ 1 by simpa using hu)
  have he : ∀ y : ℂ, ‖y‖ ≤ 66/100 → f y = Radial.Mirror.series A y (star y) :=
    fun y hy => (h y hy).tsum_eq.symm
  constructor
  · rw [he z (by linarith)]
    exact (Radial.Mirror.value ha hr.le hz hc).2
  have eq : (fun s : ℝ => f (z+(s:ℂ)*u)) =ᶠ[𝓝 0]
      (fun s : ℝ => Radial.Mirror.series A (z+(s:ℂ)*u) (star z + (s:ℂ)*star u)) := by
    have H : ContinuousAt (fun s : ℝ => ‖z+(s:ℂ)*u‖) 0 := by fun_prop
    have e : ‖z+((0:ℝ):ℂ)*u‖ < 66/100 := by simp only [Complex.ofReal_zero,zero_mul,add_zero]; linarith
    filter_upwards [H.eventually (gt_mem_nhds e)] with s hs
    rw [he _ (le_of_lt hs)]
    simp [Complex.star_def]
  have g := rt.1
  rw [← Complex.ofReal_zero] at g
  have e := g.comp_ofReal.congr_of_eventuallyEq eq
  rw [e.deriv]
  exact ⟨e.differentiableAt,rt.2⟩

def Estimates (j start len a b : ℕ) (z : ℂ) : Prop :=
  (∑ q ∈ range len, ‖discrepancy j (start+q) z‖) ≤ (a:ℝ)/10^12 ∧
  ∀ u : ℕ → ℂ, (∀ q < len, ‖u q‖ ≤ 1) →
    (∀ q < len, DifferentiableAt ℝ
      (fun s : ℝ => discrepancy j (start+q) (z+(s:ℂ)*u q)) 0) ∧
    (∑ q ∈ range len, ‖deriv (fun s : ℝ => discrepancy j (start+q) (z+(s:ℂ)*u q)) 0‖)
      ≤ (b:ℝ)/10^12

private theorem sum_errors {n a : ℕ} {L U : ℕ → ℝ} (hn : n ≤ 4)
    (h : ∀ q < n, L q ≤ U q + 1/10^18)
    (hs : (∑ q ∈ range n, U q) ≤ (a:ℝ)/10^12 - 4/10^18) :
    (∑ q ∈ range n, L q) ≤ (a:ℝ)/10^12 := by
  have t : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have e := sum_le_sum (s:=range n) (fun q hq => h q (mem_range.mp hq))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at e
  linarith only [e,t,hs]

theorem Caps.estimates {j start len a b : ℕ} (C : Caps j start len a b)
    (hj : j < 4) (hl : len ≤ 4)
    (hm : ∀ q < len, Radial.Mirror.Bound (D j (start+q))) {z : ℂ}
    (hz : ‖z‖ ≤ radius j) : Estimates j start len a b z := by
  have hrad : radius j < 18/100 := by
    have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> norm_num [radius,numer]
  have h (q : ℕ) (hq : q < len) (u : ℂ) (hu : ‖u‖ ≤ 1) :=
    (discrepancy_rep j hj (start+q)).estimates (hm q hq) hrad hz hu
  refine ⟨sum_errors hl (fun q hq => (h q hq 0 (by norm_num)).1) C.1,?_⟩
  intro u hu
  refine ⟨fun q hq => (h q hq (u q) (hu q hq)).2.1, ?_⟩
  refine sum_errors hl ?_ C.2
  intro q hq
  simpa only [Radial.Mirror.square,Radial.Mirror.gradWeight,slopeCost,Nat.cast_add] using
    (h q hq (u q) (hu q hq)).2.2

#print axioms Caps.estimates
end
end Bolza.Mirror
