import CMGlue

/-! # Each fixed pair of sheets gives a compact partial isometry
Two matching congruences can involve different winding numbers only
when the two points are antipodal on both sides. The closed graph
argument includes these endpoints.
-/

namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

theorem match_swap {a u s t : ℝ} {b c : Bool} :
    matchAt a u b c s t ↔ matchAt a u c b t s := by
  unfold matchAt
  simp only [add_comm (signed b s), and_left_comm]

private theorem signed_gap (b : Bool) (s t : ℝ) :
    |signed b s - signed b t| = |s - t| := by
  cases b
  · simp only [signed,Bool.false_eq_true,if_false]
    rw [show -s - -t = -(s - t) by ring,abs_neg]
  · rfl

private theorem short_period {a x y : ℝ} {n m : ℤ} (ha : 0 < a)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (h : x + y = (n-m : ℝ) * (2*a)) :
    |x| = |y| := by
  have hu := (abs_le.mp hx).2
  have hv := (abs_le.mp hy).2
  have hl := (abs_le.mp hx).1
  have hk := (abs_le.mp hy).1
  rcases lt_trichotomy n m with lt|eq|gt
  · have b : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    have q := mul_le_mul_of_nonneg_right b ha.le
    rw [show x = -a by linarith only [hl,hk,h,q],show y = -a by linarith only [hl,hk,h,q]]
  · subst n
    rw [sub_self,zero_mul] at h
    rw [show x = -y by linarith only [h],abs_neg]
  · have b : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    have q := mul_le_mul_of_nonneg_right b ha.le
    rw [show x = a by linarith only [hu,hv,h,q],show y = a by linarith only [hu,hv,h,q]]

theorem match_same {a u s t s' t' : ℝ} {b c : Bool} (ha : 0 < a)
    (h : matchAt a u b c s t) (k : matchAt a u b c s' t') :
    |s-s'| = |t-t'| := by
  obtain ⟨hs,ht,n,e⟩ := h
  obtain ⟨hs',ht',m,e'⟩ := k
  rw [← signed_gap b,← signed_gap c t t']
  refine short_period (n:=n) (m:=m) ha ?_ ?_ ?_
  · rw [signed_gap,abs_le]
    constructor <;> linarith only [hs.1,hs.2,hs'.1,hs'.2]
  · rw [signed_gap,abs_le]
    constructor <;> linarith only [ht.1,ht.2,ht'.1,ht'.2]
  · linarith only [e,e']

theorem match_graph {a u : ℝ} (ha : 0 < a) (b c : Bool) :
    IsCompact {x : ℝ × ℝ | matchAt a u b c x.1 x.2} := by
  let f : ℝ × ℝ → ℝ := fun x => (signed b x.1 + signed c x.2 - u) / (2*a)
  have hs (d : Bool) : Continuous (signed d) := by
    cases d
    · exact continuous_id.neg
    · exact continuous_id
  have hf : Continuous f :=
    (((hs b).comp continuous_fst |>.add ((hs c).comp continuous_snd)).sub
      continuous_const).div_const _
  have he : {x : ℝ × ℝ | matchAt a u b c x.1 x.2} =
      (Icc 0 a ×ˢ Icc 0 a) ∩ (f ⁻¹' range ((↑) : ℤ → ℝ)) := by
    have e : 2*a ≠ 0 := (mul_pos two_pos ha).ne'
    ext ⟨s,t⟩
    change matchAt a u b c s t ↔
      (s ∈ Icc 0 a ∧ t ∈ Icc 0 a) ∧ ∃ n : ℤ, (n : ℝ) = (signed b s + signed c t - u) / (2*a)
    constructor
    · rintro ⟨hs',ht,n,h⟩
      exact ⟨⟨hs',ht⟩,n,(eq_div_iff e).mpr (by linarith only [h])⟩
    · rintro ⟨⟨hs',ht⟩,n,h⟩
      exact ⟨hs',ht,n,by linarith only [(eq_div_iff e).mp h]⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage hf)

theorem match_compact {a u : ℝ} (ha : 0 < a) (b c : Bool) :
    IsCompact {s : ℝ | ∃ t, matchAt a u b c s t} := by
  have he : {s : ℝ | ∃ t, matchAt a u b c s t} =
      Prod.fst '' {x : ℝ × ℝ | matchAt a u b c x.1 x.2} := by
    ext s
    constructor
    · rintro ⟨t,h⟩
      exact ⟨(s,t),h,rfl⟩
    · rintro ⟨⟨s',t⟩,h,rfl⟩
      exact ⟨t,h⟩
  rw [he]
  exact (match_graph ha b c).image continuous_fst

#print axioms match_same
#print axioms match_compact
end
end Klein.Hexagonal
