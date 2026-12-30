import FourteenRankPairs
import Mathlib.Data.List.Perm.Subperm

/-! A nonzero Pfaffian of size n selects n distinct rows from any
spanning list for the skew pairing. Only integer linear combinations
are needed. -/
namespace Klein.Pf.Pairing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {V : Type}

theorem Alternates.tail {F : List V → ℤ} (h : Alternates F) (x : V) :
    Alternates (fun l => F (x::l)) := fun p => h (x::p)

/-- Move a selected vector to the front, preserving nonvanishing. -/
theorem Alternates.pull {F : List V → ℤ} (h : Alternates F) (p : List V)
    (x : V) (xs : List V) (ne : F (p ++ x::xs) ≠ 0) : F (x :: (p ++ xs)) ≠ 0 := by
  induction p generalizing F with
  | nil => exact ne
  | cons a p ih =>
    have u : F (a::x::(p ++ xs)) ≠ 0 := ih (h.tail a) ne
    intro k
    apply u
    exact (h [] a x (p ++ xs)).trans (by simpa using congrArg Neg.neg k)

theorem Alternates.nodup {F : List V → ℤ} (h : Alternates F) {xs : List V}
    (ne : F xs ≠ 0) : xs.Nodup := by
  induction xs generalizing F with
  | nil => exact .nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (h.tail a) ne⟩
    intro ha
    obtain ⟨p,q,rfl⟩ := List.append_of_mem ha
    have u := h.pull (a::p) a q ne
    change F (a::a::(p ++ q)) ≠ 0 at u
    have e : F (a::a::(p ++ q)) = - F (a::a::(p ++ q)) := h [] a a (p ++ q)
    omega

def combine (B : V → V → ℤ) : List (ℤ × V) → V → ℤ
  | [], _ => 0
  | (c,z)::zs, y => c * B z y + combine B zs y

def Spans (B : V → V → ℤ) (basis : List V) : Prop :=
  ∀ x, ∃ t : List (ℤ × V), (∀ e ∈ t, e.2 ∈ basis) ∧ ∀ y, B x y = combine B t y

private theorem zero_row (F : List V → ℤ) (xs : List V) :
    remove (fun _ => 0) F xs = 0 := by
  induction xs generalizing F <;> simp [remove, *]

private theorem combo_row (f g : V → ℤ) (c : ℤ) (F : List V → ℤ) (xs : List V) :
    remove (fun x => c * f x + g x) F xs = c * remove f F xs + remove g F xs := by
  induction xs generalizing F with
  | nil => simp [remove]
  | cons a xs ih =>
    simp only [remove]
    rw [ih]
    ring

theorem combine_zero {B : V → V → ℤ} {F : List V → ℤ} {xs : List V}
    (t : List (ℤ × V)) (z : ∀ e ∈ t, remove (B e.2) F xs = 0) :
    remove (combine B t) F xs = 0 := by
  induction t with
  | nil => exact zero_row _ _
  | cons e t ih =>
    rcases e with ⟨c,x⟩
    change remove (fun y => c * B x y + combine B t y) F xs = 0
    have u : remove (B x) F xs = 0 := z (c,x) (by simp)
    rw [combo_row,u,ih (fun a ha => z a (List.mem_cons_of_mem _ ha)),mul_zero,zero_add]

theorem Spans.pick {B : V → V → ℤ} {basis : List V} (span : Spans B basis)
    {F : List V → ℤ} {xs : List V} {x : V} (ne : remove (B x) F xs ≠ 0) :
    ∃ z ∈ basis, remove (B z) F xs ≠ 0 := by
  obtain ⟨t,ht,he⟩ := span x
  by_contra h
  apply ne
  rw [funext he]
  exact combine_zero t (fun e h' => by
    by_contra q
    exact h ⟨e.2, ht e h', q⟩)

theorem rank_bound {B : V → V → ℤ} {basis : List V}
    (skew : ∀ x y, B x y = - B y x) (span : Spans B basis)
    (k : ℕ) (xs : List V) (ne : value B (k+1) xs ≠ 0) :
    xs.length ≤ basis.length := by
  have alt := alternate skew (k+1)
  suffices h : ∀ p : List V, p ⊆ basis → value B (k+1) (p ++ xs) ≠ 0 →
      p.length + xs.length ≤ basis.length by
    simpa using h [] (by simp) ne
  clear ne
  induction xs with
  | nil =>
    intro p hp h
    have nd : p.Nodup := alt.nodup (by simpa using h)
    obtain ⟨q,eq,sub⟩ := List.subperm_iff.mp (nd.subperm hp)
    simpa using sub.length_le.trans_eq eq.length_eq
  | cons x xs ih =>
    intro p hp h
    have u := alt.pull p x xs h
    rw [value] at u
    obtain ⟨z,hz,hne⟩ := span.pick u
    have zp : z::p ⊆ basis := List.cons_subset.mpr ⟨hz,hp⟩
    have v : value B (k+1) ((z::p) ++ xs) ≠ 0 := hne
    have r := ih (z::p) zp v
    simp only [List.length_cons] at r ⊢
    omega

#print axioms rank_bound
end Klein.Pf.Pairing
