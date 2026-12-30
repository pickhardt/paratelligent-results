import MarkSigns
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Klein.Mark
open Pf
set_option maxHeartbeats 1500000

/-- The unsigned annulus coordinate has period one. A lift of the second
strand lies strictly between successive translates of the first at each
end. Its initial displacement r need not be one half. -/
def Between (a b : ℤ) := ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    0 < r + (a:ℝ) - b ∧ r + (a:ℝ) - b < 1

theorem Between.equal {a b : ℤ} (h : Between a b) : a = b := by
  obtain ⟨r,p,q,l,u⟩ := h
  have lt : a < b+1 := by
    have e : (a:ℝ) < b+1 := by linarith
    exact_mod_cast e
  have gt : b < a+1 := by
    have e : (b:ℝ) < a+1 := by linarith
    exact_mod_cast e
  omega

def Sign (x : ℤ) := x = 1 ∨ x = -1

def delta (B n : Matrix) (t w i : Nat) :=
  (n t i - n w i) * (B t i * B w i)

/-- Local data after matching the pants, with the quadrilaterals still
free to wind in the annuli. The integers n are measured relative to the
reference marking. The sign of a positive twist is fixed by the displayed
intersection formula. The direction comparisons d are independent signs. -/
structure Relations (g c q : L) (A B : Matrix) (d : Nat → Int) (n : Matrix) : Prop where
  signs : ∀ x ∈ g, Sign (d x)
  strip : ∀ i ∈ c, ∀ v ∈ q, ∀ w ∈ q, v ≠ w →
    cross v i = true → cross w i = true → Between (n v i) (n w i)
  direction : ∀ t ∈ g, ∀ i ∈ c, cross t i = true → A t i = d t * d i * B t i
  action : ∀ t ∈ remaining g c q, ∀ w ∈ q,
    A t w = d t * d w * (B t w + ((support c t).map (delta B n t w)).sum)

/-- A single multitwist works independently of the label of the route.
Subtracting that multitwist identifies all relative annular windings. -/
def Common (g c q : L) (n : Matrix) := ∃ m : Nat → Int,
  ∀ t ∈ q ++ remaining g c q, ∀ i ∈ support c t, n t i = m i

variable {g c q : L} {A B n : Matrix} {d : Nat → Int}

def EqualOn (g : L) (A B : Matrix) := ∀ i ∈ g, ∀ j ∈ g, A i j = B i j

theorem directions (b : Signed g B) (p : Paths g c q B)
    (r : Relations g c q A B d n) (eq : EqualOn g A B)
    {t i : Nat} (ht : t ∈ g) (hi : i ∈ c) (ti : cross t i = true) :
    d t = d i := by
  have e := (r.direction t ht i hi ti).symm.trans (eq t ht i (p.cuffs hi))
  have nz := b.support t ht i (p.cuffs hi)
  rw [if_pos ti] at nz
  rcases r.signs t ht with x|x <;> rcases r.signs i (p.cuffs hi) with y|y <;>
    rcases nz with z|z <;> simp [x,y,z] at e ⊢

theorem quadCommon (p : Paths g c q B) (r : Relations g c q A B d n) :
    ∃ m : Nat → Int, ∀ w ∈ q, ∀ i ∈ c, cross w i = true → n w i = m i := by
  have pick (i : Nat) : ∃ a : Int, ∀ w ∈ q, i ∈ c → cross w i = true → n w i = a := by
    by_cases h : i ∈ c
    · obtain ⟨v,hv,vi⟩ := p.through i h
      refine ⟨n v i,?_⟩
      intro w hw _ wi
      by_cases e : w = v
      · rw [e]
      exact (r.strip i h w hw v hv e wi vi).equal
    exact ⟨0,fun _ _ hi => (h hi).elim⟩
  exact ⟨fun i => Classical.choose (pick i),
    fun w hw i hi wi => Classical.choose_spec (pick i) w hw hi wi⟩

theorem pairSum (b : Signed g B) (p : Paths g c q B)
    (r : Relations g c q A B d n) (eq : EqualOn g A B)
    {m : Nat → Int} (f : ∀ w ∈ q, ∀ i ∈ c, cross w i = true → n w i = m i)
    {t i j k : Nat} (ht : t ∈ remaining g c q) (path : Paired q B t i j k)
    (sub : ∀ x ∈ [i,j,k], x ∈ support c t)
    (order : ∀ F : Nat → Int, ((support c t).map F).sum = F i + F j + F k) :
    (n t i - m i) + (n t j - m j) = 0 := by
  obtain ⟨w,hw,wi,wj,wk,same⟩ := path
  obtain ⟨ic,ti⟩ := List.mem_filter.mp (sub i (by simp))
  obtain ⟨jc,_⟩ := List.mem_filter.mp (sub j (by simp))
  obtain ⟨kc,_⟩ := List.mem_filter.mp (sub k (by simp))
  have tg : t ∈ g := (List.mem_filter.mp ht).1
  have wg := p.quads hw
  have di := directions b p r eq tg ic ti
  have dw := directions b p r eq wg ic wi
  have prod : d t * d w = 1 := by
    rw [di,dw]
    rcases r.signs _ (p.cuffs ic) with e|e <;> rw [e] <;> decide
  have ak := b.support w wg k (p.cuffs kc)
  rw [if_neg (by simp [wk])] at ak
  have e := r.action t ht w hw
  rw [prod,one_mul,eq _ tg _ wg,order] at e
  unfold delta at e
  rw [f w hw i ic wi,f w hw j jc wj,ak,← same] at e
  have a := b.support t tg i (p.cuffs ic)
  have u := b.support w wg i (p.cuffs ic)
  rw [if_pos ti] at a
  rw [if_pos wi] at u
  rcases a with a|a <;> rcases u with u|u <;> rw [a,u] at e <;> linarith

theorem twistsUnique (b : Signed g B) (p : Paths g c q B)
    (r : Relations g c q A B d n) (eq : EqualOn g A B) : Common g c q n := by
  obtain ⟨m,f⟩ := quadCommon p r
  refine ⟨m,?_⟩
  intro t ht x hx
  rcases List.mem_append.mp ht with hw | u
  · obtain ⟨ic,wi⟩ := List.mem_filter.mp hx
    exact f t hw _ ic wi
  obtain ⟨i,j,k,s,ij,jk,ki⟩ := p.each t u
  have a := pairSum b p r eq f u ij (by simp [s]) (by intro F; simp [s]; ring)
  have v := pairSum b p r eq f u jk (by simp [s]) (by intro F; simp [s]; ring)
  have w := pairSum b p r eq f u ki (by simp [s]) (by intro F; simp [s]; ring)
  obtain ⟨x1,x2,x3⟩ := Pf.twists _ _ _ a v w
  rw [s] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

#print axioms twistsUnique
end Klein.Mark
