import FourteenRankParity
import Mathlib.Data.List.Nodup

/-! A cut along an essential multicurve preserves the total Euler
characteristic and creates two boundary circles per curve. Negative
Euler characteristic on each component then bounds the multicurve.
We state the topological input for the actual curve indices. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- The pair records genus and number of boundary circles. -/
def deficit (piece : ℕ × ℕ) := 2 * piece.1 + piece.2 - 2

def Cut (n : ℕ) : Prop :=
  ∃ pieces : List (ℕ × ℕ), (∀ p ∈ pieces, 2 * p.1 + p.2 ≥ 3) ∧
    (pieces.map Prod.snd).sum = 2 * n ∧ (pieces.map deficit).sum = 4

private theorem boundaries (pieces : List (ℕ × ℕ)) (h : ∀ p ∈ pieces, 2 * p.1 + p.2 ≥ 3) :
    (pieces.map Prod.snd).sum ≤ 3 * (pieces.map deficit).sum := by
  induction pieces with
  | nil => simp
  | cons p ps ih =>
    have u := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have a := h p (by simp)
    simp only [List.map_cons,List.sum_cons]
    rw [deficit]
    omega

theorem Cut.bound {n : ℕ} (h : Cut n) : n ≤ 6 := by
  obtain ⟨p,a,b,c⟩ := h
  have k := boundaries p a
  omega

def DisjointCuts (I : List ℕ) (meet : ℕ → ℕ → ℕ) : Prop :=
  ∀ t : List ℕ, t ⊆ I → t.Nodup → (∀ i ∈ t, ∀ j ∈ t, meet i j = 0) → Cut t.length

def label (v : ℕ → Coordinates) (i : ℕ) := code (v i)

/- One representative per occurring label, without requiring label
injectivity before the separating and homologous cases are eliminated. -/
open Classical in
noncomputable def rep (I : List ℕ) (v : ℕ → Coordinates) (i : ℕ) : ℕ :=
  if h : ∃ j ∈ I, label v j = i then h.choose else 0

theorem section_label {I : List ℕ} {v : ℕ → Coordinates} {i : ℕ}
    (hi : i ∈ I.map (label v)) : rep I v i ∈ I ∧ label v (rep I v i) = i := by
  have h := List.mem_map.mp hi
  rw [rep,dif_pos h]
  exact h.choose_spec

theorem curve_cross {a b : Coordinates} {n : ℕ}
    (absolute : (intersection a b).natAbs = n) (small : n ≤ 1) :
    cross (code a) (code b) = false ↔ n = 0 := by
  rw [crossing,parity,decide_eq_false_iff_not]
  omega

theorem noSeven {I : List ℕ} {v : ℕ → Coordinates} {meet : ℕ → ℕ → ℕ}
    (absolute : ∀ i ∈ I, ∀ j ∈ I, (intersection (v i) (v j)).natAbs = meet i j)
    (small : ∀ i ∈ I, ∀ j ∈ I, meet i j ≤ 1) (cuts : DisjointCuts I meet) :
    ∀ t : List ℕ, (∀ i ∈ t, i ∈ I.map (label v)) → independent7 t ≠ true := by
  intro t sub ok
  simp [independent7] at ok
  obtain ⟨⟨len,nd⟩,noncross⟩ := ok
  let r := rep I v
  have hr (i : ℕ) (hi : i ∈ t) : r i ∈ I ∧ label v (r i) = i := section_label (sub i hi)
  have u : t.map r ⊆ I := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (hr i hi).1
  have d : (t.map r).Nodup := by
    apply nd.map_on
    intro i hi j hj e
    exact (hr i hi).2.symm.trans ((congrArg (label v) e).trans (hr j hj).2)
  have z : ∀ i ∈ t.map r, ∀ j ∈ t.map r, meet i j = 0 := by
    intro i hi j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    have a := (hr k hk).1
    have b := (hr l hl).1
    apply (curve_cross (absolute _ a _ b) (small _ a _ b)).mp
    change cross (label v (r k)) (label v (r l)) = false
    rw [(hr k hk).2,(hr l hl).2]
    exact noncross _ hk _ hl
  have le := (cuts _ u d z).bound
  rw [List.length_map,len] at le
  omega

#print axioms Cut.bound
#print axioms noSeven
end Klein.Pf.Homology
