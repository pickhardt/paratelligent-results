import DExact

/-! # The marked cuff circles inject into the metric quotient

At a fixed port, two signed arclengths parametrize the same point
exactly when they agree modulo the full circumference. At opposite
ports, the matching equation is both necessary and sufficient.
Distinct cuffs are disjoint. -/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000

variable {p : Marking} {i j : Fin 6} {s t : ℝ} {b c e d : Bool}

private theorem full_sum_end {a : ℝ} {n : ℤ} (ha : 0 < a)
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (h : s+t = n*(2*a)) :
    (s = 0 ∧ t = 0) ∨ (s = a ∧ t = a) := by
  rcases le_or_gt n 0 with k|k
  · have u : (n:ℝ) ≤ 0 := by exact_mod_cast k
    have v := mul_nonpos_of_nonpos_of_nonneg u ha.le
    left
    constructor <;> linarith only [h,hs.1,ht.1,v]
  · have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have v := mul_le_mul_of_nonneg_right u ha.le
    right
    constructor <;> linarith only [h,hs.2,ht.2,v]

theorem signed_period {a : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a)
    (h : ∃ n : ℤ, signed c t = signed b s + n * (2*a)) :
    s = t ∧ (b = c ∨ s = 0 ∨ s = a) := by
  by_cases eq : b = c
  · subst c
    have f : matchAt a (signed b s) b true s 0 :=
      ⟨hs,⟨le_rfl,ha.le⟩,0,by simp [signed]⟩
    have g : matchAt a (signed b s) b true t 0 :=
      ⟨ht,⟨le_rfl,ha.le⟩,by simpa only [signed,if_true,add_zero] using h⟩
    have m := match_same ha f g
    rw [sub_self,abs_zero,abs_eq_zero,sub_eq_zero] at m
    exact ⟨m,Or.inl rfl⟩
  obtain ⟨n,hn⟩ := h
  have z : (s = 0 ∧ t = 0) ∨ (s = a ∧ t = a) := by
    cases b <;> cases c <;> simp [signed] at eq hn
    · exact full_sum_end (n:=n) ha hs ht (by linarith only [hn])
    · exact full_sum_end (n:=-n) ha hs ht (by rw [Int.cast_neg]; linarith only [hn])
  rcases z with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨u.trans v.symm, .inr (.inl u)⟩
  · exact ⟨u.trans v.symm, .inr (.inr u)⟩

theorem tick_involutive (p : Marking) (i : Fin 6) (e : Bool) (r : ℝ) :
    tick p i e (tick p i e r) = r := by
  cases e <;> simp [tick]

private theorem same_port (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i))
    (h : ∃ n : ℤ, signed c t = signed b s + n * (2 * width p i)) :
    (net p).point (bank (terminal i e) b (width p i) s) =
      (net p).point (bank (terminal i e) c (width p i) t) := by
  obtain ⟨rfl,hbc⟩ := signed_period (width_pos p i) hs ht h
  rcases hbc with rfl|rfl|rfl
  · rfl
  · unfold bank
    rw [left_seam]
    cases b <;> cases c
    · rfl
    · exact seams p _ false _ _
    · exact seams p _ true _ _
    · rfl
  · unfold bank
    rw [right_seam _ (width_pos p _)]
    cases b <;> cases c
    · rfl
    · exact seams p _ false _ _
    · exact seams p _ true _ _
    · rfl

/-- The two endpoints of a cuff are read in the origin's signed coordinate.
The involution at the other port incorporates the actual twist. -/
theorem bank_eq_iff (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p j)) :
    (net p).point (bank (terminal i e) b (width p i) s) =
      (net p).point (bank (terminal j d) c (width p j) t) ↔
    i = j ∧ ∃ n : ℤ, signed c t = tick p i d (tick p i e (signed b s)) +
      n * (2 * width p i) := by
  constructor
  · intro h
    have tr := tracks_chain (point_iff_free.mp h) rfl
    apply (locate_bank ht).mp
    apply (tr.labels _ _).mp
    exact (locate_bank hs).mpr ⟨rfl,0,by simp [tick_involutive]⟩
  · rintro ⟨rfl,u⟩
    by_cases k : e = d
    · subst d
      rw [tick_involutive] at u
      exact same_port hs ht u
    obtain ⟨n,hn⟩ := u
    have h : matchAt (width p i) (shift p i) b c s t := by
      refine ⟨hs,ht,n,?_⟩
      cases e <;> cases d <;> simp [tick] at k hn <;> linarith only [hn]
    cases e <;> cases d
    · exact (k rfl).elim
    · exact (cuffs p i c b t s (match_swap.mp h)).symm
    · exact cuffs p i b c s t h
    · exact (k rfl).elim

theorem cuff_eq_iff (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i)) :
    (net p).point (bank (terminal i e) b (width p i) s) =
      (net p).point (bank (terminal i e) c (width p i) t) ↔
    ∃ n : ℤ, signed c t = signed b s + n * (2 * width p i) := by
  rw [bank_eq_iff hs ht,tick_involutive,and_iff_right rfl]

theorem stitch_iff (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i)) :
    (net p).point (bank (origin i) b (width p i) s) =
      (net p).point (bank (target i) c (width p i) t) ↔
    matchAt (width p i) (shift p i) b c s t := by
  refine ⟨fun h => ?_,cuffs p i b c s t⟩
  obtain ⟨_,n,hn⟩ := (bank_eq_iff (b:=b) (c:=c) (e:=true) (d:=false) hs ht).mp h
  simp only [tick,if_true,Bool.false_eq_true,if_false] at hn
  exact ⟨hs,ht,n,by linarith only [hn]⟩

#print axioms bank_eq_iff
#print axioms cuff_eq_iff
#print axioms stitch_iff
end
end Klein.Hexagonal
