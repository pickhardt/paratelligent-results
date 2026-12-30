import PathRoute
import PathGram

/-! Factor the mean directional derivative out of the trace. The remaining
states have zero weighted slope at the regular metric, so the centered Gram
bound gives the variance required by the interpolation theorem. -/
namespace Klein.Box.Tetra
open Real Finset Set
noncomputable section

private theorem trace_pos (w : Word) (y : Point) : 0 < w.value y :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,mem_range.mpr w.ne⟩

private theorem centered_sum (w : Word) (c d : Point) :
    (∑ j ∈ Finset.range w.n, massAt w c j * dot (slope w c j) d) = 0 := by
  have hm : combineRows w.n (massAt w c) (slope w c) = 0 := by
    funext k
    simp only [combineRows, slope, Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul,
      Pi.zero_apply]
    change (∑ j ∈ Finset.range w.n, massAt w c j * (w.term j).grad c k) -
      w.value c * mean w c k = 0
    unfold mean
    have ht := (trace_pos w c).ne'
    field_simp
  rw [← dot_combine, hm]
  simp [dot]

private theorem shift_trace (w : Word) (y : Point) (a : ℝ) :
    log (w.value y) =
      a + log (∑ j ∈ Finset.range w.n, exp ((w.term j).value y - a)) := by
  simp only [exp_sub, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  change log (w.value y) = a + log (w.value y / exp a)
  rw [Real.log_div (trace_pos w y).ne' (exp_pos a).ne', log_exp]
  ring

variable {L : ℝ} {c x : Point}

/-- The state expansion along the straight segment supplies all the
analytic data for interpolation of its logarithmic trace. -/
def interpolation (ref : Reference L c) (h : Close x c) (i : Fin 15)
    (sh : Shape (word i) c) (F : ℝ → ℝ)
    (he : ∀ s ∈ Icc (0:ℝ) 1, F s = log ((word i).value (seg c x s))) :
    Klein.CircuitData F := by
  let m := dot (mean (word i) c) (x-c)
  let r := fun j => along ref h i j m
  have hf (j : ℕ) : exp ((r j).jet.f 0) = massAt (word i) c j := by
    simp only [r, along_f, seg_zero, mul_zero, sub_zero, massAt]
  have hg (j : ℕ) : (r j).jet.g 0 = dot (slope (word i) c j) (x-c) := by
    simp only [r, along_g, m, slope, dot, Pi.sub_apply, sub_mul, sum_sub_distrib]
  refine ⟨(word i).n, (word i).ne, 0, m, r, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [he s hs, zero_add]
    simp only [r, along_f]
    exact shift_trace (word i) (seg c x s) (m*s)
  · simp only [hf, hg]
    exact centered_sum (word i) c (x-c)
  · simp only [hg]
    exact (sh.bounds h).1
  · simp only [hf, hg]
    exact (sh.bounds h).2

#print axioms interpolation
end
end Klein.Box.Tetra
