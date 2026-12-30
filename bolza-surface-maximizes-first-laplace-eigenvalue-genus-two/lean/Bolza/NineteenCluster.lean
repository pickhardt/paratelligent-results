import NineteenWindow

/-! # Isolating the first two clusters

Index the positive spectrum from zero, with multiplicity. Parseval
includes the constant mode, indexed separately by withZero. The heat
estimate excludes every extra index at or below six. -/
namespace Bolza.Quasi
open Finset
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 10000

def secondCenter : ℝ := 5.3536013411889699167003161
def thirdCenter : ℝ := 8.2495548152006576577748647

structure Cluster (lam : ℕ → ℝ) where
  a : Finset ℕ
  b : Finset ℕ
  c : Finset ℕ
  ca : a.card = 3
  cb : b.card = 4
  cc : c.card = 2
  ma : ∀ i ∈ a, |lam i - center| ≤ 0.000000464
  mb : ∀ i ∈ b, |lam i - secondCenter| ≤ 0.00000243
  mc : ∀ i ∈ c, |lam i - thirdCenter| ≤ 0.000000585
  budget : Budget lam
  ordered : Monotone lam

variable {lam : ℕ → ℝ}

theorem Bands.fullSpectrum (q : Bands (withZero lam)) (budget : Budget lam)
    (ordered : Monotone lam) : Nonempty (Cluster lam) := by
  obtain ⟨t,_,_,_,tf,tu,th,f,u,h⟩ := q
  obtain ⟨a,ca,ma⟩ := t.T.positive_window (r:=0.000000464) tf f (by norm_num) (by decide)
    (by norm_num [center]) budget (by norm_num [center]) (by norm_num) (by norm_num [cost,abs_div])
  obtain ⟨b,cb,mb⟩ := t.U.positive_window (r:=0.00000243) tu u (by norm_num) (by decide)
    (by norm_num) budget (by norm_num) (by norm_num) (by norm_num [cost,abs_div])
  obtain ⟨c,cc,mc⟩ := t.E.positive_window (r:=0.000000585) th h (by norm_num) (by decide)
    (by norm_num) budget (by norm_num) (by norm_num) (by norm_num [cost,abs_div])
  exact ⟨⟨a,b,c,ca,cb,cc,ma,mb,mc,budget,ordered⟩⟩

namespace Cluster
variable (s : Cluster lam)

theorem disjoint : Disjoint s.a s.b := by
  apply disjoint_left.mpr
  intro i ia ib
  have u := (abs_le.mp (s.ma i ia)).2
  have l := (abs_le.mp (s.mb i ib)).1
  unfold center at u
  unfold secondCenter at l
  linarith

def heatData : HeatData (lam 0) where
  lam := lam
  first := rfl
  budget := s.budget
  a := s.a
  b := s.b
  c := s.c
  ab := s.disjoint
  abc := by
    apply disjoint_left.mpr
    intro i iab ic
    have l := (abs_le.mp (s.mc i ic)).1
    unfold thirdCenter at l
    rcases mem_union.mp iab with ia|ib
    · have u := (abs_le.mp (s.ma i ia)).2
      unfold center at u
      linarith
    · have u := (abs_le.mp (s.mb i ib)).2
      unfold secondCenter at u
      linarith
  sizes := ⟨s.ca,s.cb,s.cc⟩
  modesA := fun i h => (s.ma i h).trans (by norm_num)
  modesB := fun i h => (s.mb i h).trans (by norm_num)
  modesC := fun i h => (s.mc i h).trans (by norm_num)

theorem low (i : ℕ) : lam i ≤ 6 ↔ i ∈ s.a ∪ s.b := by
  constructor
  · intro h
    have k : i ∈ s.a ∪ s.b ∪ s.c := s.heatData.exhaust i h
    rcases mem_union.mp k with v | ic
    · exact v
    have l := (abs_le.mp (s.mc i ic)).1
    unfold thirdCenter at l
    linarith
  · intro h
    rcases mem_union.mp h with ha|hb
    · have k := (abs_le.mp (s.ma i ha)).2
      unfold center at k
      linarith
    · have k := (abs_le.mp (s.mb i hb)).2
      unfold secondCenter at k
      linarith

theorem first_iff (i : ℕ) : lam i ≤ 5 ↔ i ∈ s.a := by
  constructor
  · intro h
    rcases mem_union.mp ((s.low i).mp (by linarith)) with h'|h'
    · exact h'
    have k := (abs_le.mp (s.mb i h')).1
    unfold secondCenter at k
    linarith
  · intro h
    have k := (abs_le.mp (s.ma i h)).2
    unfold center at k
    linarith

private theorem initial (f : ℕ → ℝ) (mono : Monotone f) (S : Finset ℕ) (r : ℝ)
    (h : ∀ i, f i ≤ r ↔ i ∈ S) (i : ℕ) : i ∈ S ↔ i < S.card := by
  constructor
  · intro hi
    have k : range (i+1) ⊆ S := by
      intro j hj
      exact (h j).mp ((mono (Nat.le_of_lt_succ (mem_range.mp hj))).trans ((h i).mpr hi))
    have l := card_le_card k
    rw [card_range] at l
    omega
  · intro hi
    by_contra hx
    have k : S ⊆ range i := by
      intro j hj
      exact mem_range.mpr (lt_of_not_ge (fun ge => hx ((h i).mp ((mono ge).trans ((h j).mpr hj)))))
    have lt := card_le_card k
    rw [card_range] at lt
    omega

theorem indices (i : ℕ) : i ∈ s.a ↔ i < 3 := by
  simpa only [s.ca] using initial lam s.ordered s.a 5 s.first_iff i

theorem seven (i : ℕ) : i ∈ s.a ∪ s.b ↔ i < 7 := by
  simpa only [card_union_of_disjoint s.disjoint,s.ca,s.cb] using initial lam s.ordered
    (s.a ∪ s.b) 6 s.low i

include s in
theorem location :
    (∀ i < 3, |lam i - center| ≤ 0.000000464) ∧
    (∀ i, 3 ≤ i → i < 7 → |lam i - secondCenter| ≤ 0.00000243) ∧
    (∀ i, 7 ≤ i → 6 < lam i) := by
  refine ⟨fun i hi => s.ma i ((s.indices i).mpr hi),?_,?_⟩
  · intro i h hi
    exact s.mb i ((mem_union.mp ((s.seven i).mpr hi)).resolve_left
      (fun m => (not_lt.mpr h) ((s.indices i).mp m)))
  · intro i h
    exact lt_of_not_ge (fun k => (not_lt.mpr h) ((s.seven i).mp ((s.low i).mp k)))

include s in
theorem separation (i : ℕ) (hi : i = 0 ∨ 3 < i) :
    1.5 ≤ |withZero lam i - center| := by
  rcases i with _|i
  · norm_num [withZero,center,abs_div]
  · have h : 3 ≤ i := by omega
    rw [show withZero lam (i+1) = lam i from rfl]
    apply le_trans _ (le_abs_self _)
    by_cases early : i < 7
    · have z := (abs_le.mp (s.location.2.1 i h early)).1
      unfold secondCenter at z
      unfold center
      linarith only [z]
    · unfold center
      linarith only [s.location.2.2 i (by omega)]

#print axioms location
#print axioms separation
end Cluster
end
end Bolza.Quasi
