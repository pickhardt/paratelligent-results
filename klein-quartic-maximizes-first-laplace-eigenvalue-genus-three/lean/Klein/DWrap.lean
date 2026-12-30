import DCuff

/-! Local coordinates of the signed interval modulo twice its length. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

variable {a s t : ℝ} {b c : Bool}

theorem other_bank {u : ℝ} (ha : 0 < a) (b : Bool) (hs : s ∈ Icc 0 a) :
    ∃ c t, matchAt a u b c s t := by
  let r := (u - signed b s + a) / (2*a)
  let t := Int.fract r * (2*a) - a
  have eq : signed b s + t = u + ((-⌊r⌋ : ℤ) : ℝ) * (2*a) := by
    unfold t
    rw [Int.fract,sub_mul,show r * (2*a) = u - signed b s + a from
      div_mul_cancel₀ _ (by positivity),Int.cast_neg]
    ring
  have h : -a ≤ t ∧ t ≤ a := by
    unfold t
    constructor
    · linarith only [mul_nonneg (Int.fract_nonneg r) (show 0 ≤ 2*a by positivity)]
    · linarith only [mul_le_of_le_one_left (show 0 ≤ 2*a by positivity) (Int.fract_lt_one r).le]
  rcases le_total 0 t with k|k
  · exact ⟨true,t,hs,⟨k,h.2⟩,-⌊r⌋,eq⟩
  · exact ⟨false,-t,hs,⟨neg_nonneg.mpr k,neg_le.mp h.1⟩,-⌊r⌋,by simpa [signed] using eq⟩

theorem period_shift (h : c = b ∨ s = 0 ∨ s = a) :
    ∃ n : ℤ, signed c s = signed b s + n * (2*a) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨0,by simp [signed]⟩
  · cases b <;> cases c
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp [signed];ring⟩
    · exact ⟨-1,by simp [signed];ring⟩
    · exact ⟨0,by simp⟩

theorem period_small {x : ℝ} {n : ℤ} (ha : 0 < a)
    (h : |x| < 2*a) (he : x = n*(2*a)) : x = 0 := by
  rcases lt_trichotomy n 0 with k|k|k
  · have b : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [(abs_lt.mp h).1,he,mul_le_mul_of_nonneg_right b ha.le]
  · simp [he,k]
  · have b : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [(abs_lt.mp h).2,he,mul_le_mul_of_nonneg_right b ha.le]

theorem signed_sub (b : Bool) (x y : ℝ) : signed b (x-y) = signed b x - signed b y := by
  cases b <;> simp [signed,sub_eq_add_neg,add_comm]

theorem signed_abs (b : Bool) (x : ℝ) : |signed b x| = |x| := by
  cases b <;> simp [signed]

theorem local_match {u : ℝ} (ha : 0 < a) (h : matchAt a u b c s t) :
    ∃ R > 0, ∀ d e x y, (d = b ∨ s = 0 ∨ s = a) → |x-s| < R →
      matchAt a u d e x y → (e = c ∨ t = 0 ∨ t = a) ∧ signed d (x-s) + signed e (y-t) = 0 := by
  let P (v : Bool × Bool) (R : ℝ) := ∀ x y, |x-s| < R → matchAt a u v.1 v.2 x y →
    ∃ z, matchAt a u v.1 v.2 s z
  have small : ∀ i A B, A ≤ B → P i B → P i A :=
    fun _ _ _ l k x y g => k x y (g.trans_le l)
  have ex : ∀ v, ∃ R, 0 < R ∧ P v R := by
    intro v
    by_cases k : ∃ z, matchAt a u v.1 v.2 s z
    · exact ⟨1,zero_lt_one,fun _ _ _ _ => k⟩
    · have m := (match_compact (u:=u) ha v.1 v.2).isClosed.isOpen_compl
      obtain ⟨R,hR,j⟩ := Metric.mem_nhds_iff.mp (m.mem_nhds (show s ∈ _ from k))
      exact ⟨R,hR,fun x y l g => (j (show x ∈ Metric.ball s R by
        rwa [Metric.mem_ball,Real.dist_eq]) ⟨y,g⟩).elim⟩
  obtain ⟨R,hR,k⟩ := uniform_finite small ex
  refine ⟨min R a,lt_min hR ha,?_⟩
  intro d e x y hd hx m
  obtain ⟨z,hz⟩ := k (d,e) x y (lt_min_iff.mp hx).1 m
  obtain ⟨n,hn⟩ := period_shift (a:=a) hd
  obtain ⟨l,hl⟩ := h.2.2
  obtain ⟨j,hj⟩ := hz.2.2
  change signed d s + signed e z = _ at hj
  obtain ⟨rfl,hc⟩ := signed_period (b:=c) (c:=e) ha h.2.1 hz.2.1
    ⟨j-l-n,by simp only [Int.cast_sub];linarith only [hn,hl,hj]⟩
  refine ⟨hc.imp Eq.symm id,?_⟩
  obtain ⟨w,hw⟩ := m.2.2
  apply period_small (n:=w-j) ha
  · refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [signed_abs,signed_abs,← match_same ha m hz]
    linarith only [(lt_min_iff.mp hx).2]
  · rw [signed_sub,signed_sub,Int.cast_sub]
    linarith only [hw,hj]

theorem offset_match {u x y : ℝ} {d e : Bool} (h : matchAt a u b c s t)
    (hd : d = b ∨ s = 0 ∨ s = a) (he : e = c ∨ t = 0 ∨ t = a)
    (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 a)
    (l : signed d (x-s) + signed e (y-t) = 0) :
    matchAt a u d e x y := by
  obtain ⟨m,hm⟩ := h.2.2
  obtain ⟨n,hn⟩ := period_shift (a:=a) hd
  obtain ⟨k,hk⟩ := period_shift (a:=a) he
  refine ⟨hx,hy,m+n+k,?_⟩
  rw [signed_sub,signed_sub] at l
  simp only [Int.cast_add]
  linarith only [hm,hn,hk,l]

#print axioms local_match
end
end Klein.Hexagonal
