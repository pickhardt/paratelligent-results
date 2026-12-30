import KDensityNorm
namespace Klein.KDensity
open Klein.Fix Klein.Play Klein.Column Finset
noncomputable section
set_option maxHeartbeats 300000

private theorem abs_small {b : B} {v : ℝ} (e : b.Has v) (hb : small b = true) :
    |v| ≤ 100000 := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨l,u⟩ := e hb.1
  have hl : (-100000:ℝ)*unit ≤ (b.l:ℝ) := by exact_mod_cast hb.2.1
  have hu : (b.h:ℝ) ≤ (100000:ℝ)*unit := by exact_mod_cast hb.2.2
  rw [abs_le]
  exact ⟨le_of_mul_le_mul_right (hl.trans l) unit_pos,le_of_mul_le_mul_right (u.trans hu) unit_pos⟩

variable {e : ℤ}

private theorem poly_le (v : smallData (radialData e) table = true)
    {i a : ℕ} (hi : i < 137) (ha : a < 52) : |localCoeff e i a| ≤ 100000 := by
  unfold smallData at v
  have b := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp v).1 i (List.mem_range.mpr hi)
  have c := List.all_eq_true.mp b a (List.mem_range.mpr ha)
  simp only [radialData,get_tab] at c
  exact abs_small (local_has e i a) c

private theorem moment_le (v : smallData (radialData e) table = true)
    {d i : ℕ} (hd : d < 20) (hi : i < count d) (y : Bool) :
    |momentR d i y| ≤ 100000 := by
  unfold smallData at v
  have b := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp v).2 d (List.mem_range.mpr hd)
  have c := List.all_eq_true.mp b i (List.mem_range.mpr hi)
  simp only [table,get_tab,crossB,Bool.and_eq_true] at c
  cases y
  · exact abs_small (B.rat_has _ _) c.1
  · exact abs_small (B.rat_has _ _) c.2

private theorem sum_bound {n : ℕ} {f : ℕ → ℝ} {A : ℝ}
    (h : ∀ a ∈ range n, |f a| ≤ A) :
    |∑ a ∈ range n, f a| ≤ (n:ℝ)*A := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h

private theorem coeffPair_le (v : smallData (radialData e) table = true)
    (d p i : ℕ) (hi : i < count d) :
    |coeffPair e d p i| ≤ 52 * (100000 * 100000) := by
  unfold count at hi
  unfold coeffPair
  dsimp only
  split
  · unfold convolution
    refine le_trans (sum_bound (A := 100000*100000) ?_) (by norm_num)
    intro a ha
    split
    · rename_i h
      rw [abs_mul]
      exact mul_le_mul (poly_le v (by omega) (mem_range.mp ha))
        (poly_le v (by omega) h.2) (abs_nonneg _) (by norm_num)
    · norm_num
  · norm_num

private theorem coefficient_le (v : smallData (radialData e) table = true)
    (d p : ℕ) (hd : d < 20) (u : Bool) :
    |∑ i ∈ range (count d), momentR d i u * coeffPair e d p i| ≤ 10^19 := by
  have a : (count d : ℝ) ≤ 137 := by
    exact_mod_cast (show count d ≤ 137 from Nat.sub_le _ _)
  refine le_trans (sum_bound (A := 100000*(52*(100000*100000))) ?_) (by linarith only [a])
  intro i hi
  rw [abs_mul]
  exact mul_le_mul (moment_le v hd (mem_range.mp hi) u)
    (coeffPair_le v d p i (mem_range.mp hi)) (abs_nonneg _) (by norm_num)

theorem coarse_bound (v : smallData (radialData e) table = true)
    (d p : ℕ) (hd : d < 20) (hp : ¬p < 36) :
    tiny.Has (coeffNorm e d p * (301/1000)^degree e d p) := by
  have r : |re e d p| ≤ 10^19 := by
    have ne : p ≠ 0 := by omega
    simpa only [re,offset,ne,and_false,if_false,Int.cast_zero,sub_zero] using
      (coefficient_le v d p hd false)
  have b : |im e d p| ≤ 10^19 := coefficient_le v d p hd true
  have n : coeffNorm e d p ≤ 10^20 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    have x := pow_le_pow_left₀ (abs_nonneg _) r 2
    have y := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at x y
    linarith only [x,y]
  have u : 70 ≤ degree e d p := by unfold degree; split <;> omega
  have w := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 301/1000) (by norm_num) u
  intro _
  have a : 0 ≤ coeffNorm e d p := Real.sqrt_nonneg _
  constructor
  · rw [show tiny.l = 0 by rfl,Int.cast_zero]
    exact mul_nonneg (mul_nonneg a (by positivity)) unit_pos.le
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul n w (by positivity) (by norm_num)) unit_pos.le)
    norm_num [tiny,unit]

theorem harmonics_has (v : smallData (radialData e) table = true) (d : ℕ) (hd : d < 20) :
    (harmonicsB (radialData e) e d).Has (harmonics e d) := by
  apply B.Has.mul (B.ofInt_has _)
  apply total
  intro p _
  split
  · simp only [table,get_tab]
    exact (coeffNorm_has e d p).mul (power_has _)
  · exact coarse_bound v d p hd (by assumption)

/-- Work abstractly here so elaboration does not evaluate the data table. -/
private theorem checked {a : Bool} {b : B} {x : ℝ} (h : a = true → b.Has x) :
    (if a then b else (⟨0,0,false⟩ : B)).Has x := by
  split
  · exact h (by assumption)
  · intro hx; contradiction

theorem envelope_has (e : ℤ) : (envelopeB e).Has (envelope e) :=
  checked (a := smallData (radialData e) table)
    (b := totalB (harmonicsB (radialData e) e) 20) (x := envelope e)
    (fun v => total 20 (fun i hi => harmonics_has v i (mem_range.mp hi)))

private theorem upper {b : B} {x : ℝ} {v : ℤ} (h : b.Has x)
    (ok : (b.ok && decide (1000*b.h ≤ v*unit)) = true) :
    x ≤ (v:ℝ)/1000 := by
  obtain ⟨flag,z⟩ := (Bool.and_eq_true _ _).mp ok
  have q : 1000 * (b.h:ℝ) ≤ (v:ℝ) * (unit:ℝ) := by
    exact_mod_cast of_decide_eq_true z
  apply le_of_mul_le_mul_right _ unit_pos
  linarith only [q,(h flag).2]

theorem envelope_le {e v : ℤ} (ok : passes e v = true) :
    envelope e ≤ (v:ℝ)/1000 := upper (v := v) (envelope_has e) ok

#print axioms envelope_le
end
end Klein.KDensity
