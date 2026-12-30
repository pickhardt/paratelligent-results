import Unmarked
import Collar
import CircuitBounds
namespace Klein
open Pf Real
set_option maxHeartbeats 3000000

def Free (torus : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ i j k, i < j → j < k → k < 19 → ¬ torus i j k

def first19 (f : ℕ → ℕ) := (List.range 19).map f

/-- The three alternatives requiring estimates for a dependent triple.
Lengths are those of the straightened boundaries unless denoted by P
(total original length) or p (shorter triangular perimeter). -/
inductive CircuitCase (lam P : ℝ) : Prop
  | allEssential (h k p a b : ℝ) (pos : 0 ≤ p) (half : 2*p ≤ P)
      (angle : a^2+b^2=1) (hs : 3.92932 ≤ h) (ks : 3.92932 ≤ k)
      (tri : cosh (h/6) ≤ a * cosh (p/6))
      (hex : cosh (k/12) ≤ b * cosh (P/12))
  | separating (h : ℝ) (sep : cosh (3.92932/2)-1/2 ≤ cosh (h/6))
      (ann : cosh (h/6) ≤ cosh (P/6)/2)
  | capped (b : ℝ) (pos : 0 < b) (cut : Collar.Cut lam b 2)
      (ann : cosh (b/12)^2 ≤ cosh (P/12)^2 - 3/4)

theorem CircuitCase.exclude {lam P : ℝ} (c : CircuitCase lam P)
    (gap : 2.617 ≤ lam) (lo : 0 ≤ P) (hi : P ≤ 3*4.19) : False := by
  cases c with
  | allEssential _ _ _ _ _ p q e f g i j => exact Circuit.essential lo hi p q e f g i j
  | separating _ h e => exact Circuit.single lo hi h e
  | capped b p cut ann =>
    have l := Collar.long cut gap p (by norm_num)
    exact Circuit.cappedHex lo hi (by linarith only [l]) ann

/-- Local inputs to be justified on the surface. The first two cut
conditions are used before identifying curves by their labels. -/
structure ShortData (lam : ℝ) (l : ℕ → ℝ) (f : ℕ → ℕ) (torus : ℕ → ℕ → ℕ → Prop)
    (A : Matrix) : Prop where
  bound : ∀ i < 19, f i < 64
  separating : ∀ i < 19, f i = 0 → Collar.Cut lam (l i) 1
  homologous : ∀ i < 19, ∀ j < 19, i ≠ j → f i ≠ 0 → f i = f j →
    Collar.Cut lam (l i + l j) 2
  circuit : ∀ i < 19, ∀ j < 19, ∀ k < 19,
    cross (f i) (f j) = true → f k = (f i ^^^ f j) →
    (∃ a b c, a < b ∧ b < c ∧ c < 19 ∧ List.Perm [i,j,k] [a,b,c] ∧ torus a b c) ∨
      CircuitCase lam (l i + l j + l k)
  signed : Signed (first19 f) A
  diamond : ∀ i ∈ first19 f, ∀ j ∈ first19 f, ∀ c ∈ first19 f, ∀ d ∈ first19 f,
    cross i j = true → cross c i = true → cross c j = true →
    cross d i = true → cross d j = true → cross c d = false →
    A c i * A d j = A c j * A d i

theorem ShortData.system {lam : ℝ} {l : ℕ → ℝ} {f : ℕ → ℕ}
    {torus : ℕ → ℕ → ℕ → Prop} {A : Matrix} (a : ShortData lam l f torus A)
    (gap : 2.617 ≤ lam) (lo : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (no : Free torus) : Six.System (first19 f) := by
  have short (i : ℕ) (h : i < 19) := (sorted (show i ≤ 18 by omega)).trans_lt hi
  have nz (i : ℕ) (h : i < 19) : f i ≠ 0 := by
    intro e
    have r := Collar.long (a.separating i h e) gap (by linarith [lo i]) (by norm_num)
    linarith [short i h]
  refine ⟨by simp [first19],?_,?_,?_,A,a.signed,?_⟩
  · apply List.nodup_range.map_on
    intro i hi j hj e
    have u := List.mem_range.mp hi
    have v := List.mem_range.mp hj
    by_contra ne
    have r := Collar.long (a.homologous i u j v ne (nz i u) e) gap
      (by linarith [lo i,lo j]) (by norm_num)
    linarith [short i u,short j v]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact ⟨Nat.pos_of_ne_zero (nz _ (List.mem_range.mp hi)),a.bound _ (List.mem_range.mp hi)⟩
  · intro x hx y hy c z
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,hk,e⟩ := List.mem_map.mp z
    have u := List.mem_range.mp hi
    have v := List.mem_range.mp hj
    have w := List.mem_range.mp hk
    rcases a.circuit i u j v k w c e with ⟨p,q,r,pq,qr,hr,_,bad⟩|case'
    · exact no p q r pq qr hr bad
    · exact case'.exclude gap (by linarith [lo i,lo j,lo k])
        (by linarith [short i u,short j v,short k w])
  · intro i hi j hj c hc d hd ij ci cj di dj cd
    have e := a.diamond i hi j hj c hc d hd ij ci cj di dj cd
    have u := a.signed.support _ hc _ hj
    have v := a.signed.support _ hd _ hj
    rw [if_pos cj] at u
    rw [if_pos dj] at v
    rcases u with u|u <;> rcases v with v|v <;> rw [u,v] at e ⊢ <;> linarith

#print axioms ShortData.system
end Klein
