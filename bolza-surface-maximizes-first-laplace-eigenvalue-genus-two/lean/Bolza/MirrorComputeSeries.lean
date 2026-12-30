import MirrorComputeCore
import MirrorArith


/-! Exact coefficient sequences and their finite interval evaluations.
The Taylor coefficients of a power are formed by Cauchy multiplication.
All indices outside the memoized range still denote the exact operation. -/
namespace Bolza.Mirror
open Finset
noncomputable section
set_option maxHeartbeats 2500000

abbrev T := ℕ → ℂ
def Tracks (a : Vec C) (f : T) := ∀ k, (a.get k).Has (f k)

@[simp] theorem tab_get {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) :
    (tab n f).get i = f i := by simp [tab,Vec.get]

theorem totalC {f : ℕ → C} {g : ℕ → ℂ} (n : ℕ) (h : ∀ k, (f k).Has (g k)) :
    (total f n).Has (∑ k ∈ range n, g k) := by
  induction n with
  | zero => simpa [total] using C.zero_has
  | succ n ih => rw [total,sum_range_succ]; exact ih.add (h n)

theorem totalI {f : ℕ → I} {g : ℕ → ℝ} (n : ℕ) (h : ∀ k, (f k).Has (g k)) :
    (total f n).Has (∑ k ∈ range n, g k) := by
  induction n with
  | zero => simpa [total] using I.zero_has
  | succ n ih => rw [total,sum_range_succ]; exact ih.add (h n)

theorem powC_has {a : C} {z : ℂ} (h : a.Has z) (n : ℕ) : (powC a n).Has (z^n) := by
  induction n with
  | zero => simpa [powC] using C.one_has
  | succ n ih => rw [powC,pow_succ]; exact ih.mul h

theorem powI_has {a : I} {z : ℝ} (h : a.Has z) (n : ℕ) : (powI a n).Has (z^n) := by
  induction n with
  | zero => simpa [powI] using I.one_has
  | succ n ih => rw [powI,pow_succ]; exact ih.mul h

def radius (j : ℕ) := (numer j : ℝ) / 10000000

theorem radius_has (j : ℕ) : (radiusB j).Has (radius j) := by
  convert I.rat_has (numer j) 10000000 using 1

def p : ℝ := Real.sqrt (Real.sqrt 2 - 1) / (1 + Real.sqrt (2 - Real.sqrt 2))

theorem p_has : pB.Has p := by
  have two : (I.rat 2 1).Has 2 := by simpa using I.rat_has 2 1
  exact ((two.sqrt.sub I.one_has).sqrt).div (I.one_has.add (two.sub two.sqrt).sqrt)

def center (j : ℕ) : ℂ := Complex.I * ((((8*j+4:ℕ):ℝ) / 100 : ℝ) : ℂ)

theorem ctr_has (j : ℕ) : (ctrB j).Has (center j) := by
  unfold ctrB center
  apply C.imag_has.mul
  apply C.ofI_has
  convert I.rat_has (8*j+4) 100 using 1

def unitSeries (j : ℕ) : T :=
  let v := (1 + (p:ℂ)*center j)⁻¹
  fun k => v * (-((p:ℂ)*v)) ^ k

theorem inv_has (j : ℕ) : Tracks (invB j) (unitSeries j) := by
  have v := (C.one_has.add (p_has.ofI.mul (ctr_has j))).inv
  intro k
  simp only [invB,tab_get]
  exact v.mul (powC_has (p_has.ofI.mul v).neg k)

def disk (j : ℕ) : T := fun k =>
  ((p:ℂ) + center j) * unitSeries j k + if k=0 then 0 else unitSeries j (k-1)

theorem disk_has (j : ℕ) : Tracks (diskB j) (disk j) := by
  intro k
  simp only [diskB,disk,tab_get]
  apply ((p_has.ofI.add (ctr_has j)).mul (inv_has j k)).add
  split
  · exact C.zero_has
  · exact inv_has j _

def mulSeries (f g : T) : T := fun k => ∑ a ∈ range (k+1), f a * g (k-a)

theorem mul_has {a b : Vec C} {f g : T} (hf : Tracks a f) (hg : Tracks b g) :
    Tracks (mulB a b) (mulSeries f g) := by
  intro k
  simp only [mulB,mulSeries,tab_get]
  exact totalC _ fun i => (hf i).mul (hg (k-i))

def power (j : ℕ) : ℕ → T
  | 0 => fun k => if k=0 then 1 else 0
  | n+1 => mulSeries (power j n) (disk j)

theorem powRow_has (j m : ℕ) : Tracks (powRow (diskB j) m) (power j m) := by
  induction m with
  | zero =>
    intro k
    simp only [powRow,power,tab_get]
    split
    · exact C.one_has
    · exact C.zero_has
  | succ m ih => exact mul_has ih (disk_has j)

theorem accumulated (f : Vec C) (n m : ℕ) : (accumulate f n).get m = powRow f m := by
  induction n generalizing m with
  | zero => simp only [accumulate,tab_get]
  | succ n ih =>
    simp only [accumulate,tab_get,ih]
    split
    · subst m; rfl
    · rfl

theorem powers_has (j m : ℕ) : Tracks ((powersB j).get m) (power j m) := by
  rw [powersB, accumulated]; exact powRow_has j m

#print axioms powers_has
end
end Bolza.Mirror
