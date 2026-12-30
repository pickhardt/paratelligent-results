import GDMass
import GDEndpoint
import PathCircuit
import Path

/-! # Logarithmic barriers along a straight segment

At either endpoint it suffices that the six cuff half-lengths and
the fifteen half-traces exceed the corresponding thresholds. No
length function is required at the intermediate parameters. The
comparison at an alleged boundary hit uses only an upper estimate
for one marked length there. -/
namespace Klein.Box
open Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

/-- The trial bound u dominates one of the 21 lengths. -/
def Dominates (x : Point) (u : ℝ) : Prop :=
  0 ≤ u ∧ ((∃ k : Fin 12, k.val < 6 ∧ x k ≤ u/2) ∨
    (∃ i : Fin 15, halfTrace i x ≤ cosh (u/2)))

def Above (x : Point) : Prop :=
  (∀ k : Fin 12, k.val < 6 → 3.92932/2 < x k) ∧
  (∀ i : Fin 15, cosh (3.92932 / 2) < (word i).value x)

variable {c x : Point} {L u : ℝ} {ls : ℕ → ℝ}

theorem Reference.gap (r : Reference L c) : L - 0.006627 ≤ 3.92932 := by
  linarith only [r.bounds.2]

theorem Reference.above (r : Reference L c) : Above c := by
  refine ⟨?_,Play.initial_trace r⟩
  intro k hk
  rw [r.coordinates,if_pos hk]
  linarith only [r.bounds.1]

theorem Location.above (loc : Location x ls) (sys : ∀ i, 3.92932 < ls i) : Above x := by
  constructor
  · intro k hk
    obtain ⟨j,_,e⟩ := loc.cuffs k hk
    rw [e]
    linarith only [sys j]
  intro i
  have a : 0 < ls (loc.index i)/2 := by linarith only [sys (loc.index i)]
  rw [loc.expansion,cosh_lt_cosh,abs_of_pos a,abs_of_pos (by norm_num : (0:ℝ) < 3.92932/2)]
  linarith only [sys (loc.index i)]

theorem Above.lower (a : Above x) (pos : Positive x) (test : Dominates x u) :
    3.92932 < u := by
  rcases test with ⟨nn,⟨k,hk,e⟩|⟨i,e⟩⟩
  · linarith only [a.1 k hk,e]
  have s := lt_of_lt_of_le (a.2 i) ((trace_expansion i pos).trans_le e)
  rw [cosh_lt_cosh,abs_of_nonneg (div_nonneg nn (by norm_num : (0:ℝ) ≤ 2)),abs_of_pos (by norm_num : (0:ℝ) < 3.92932/2)] at s
  linarith only [s]

private theorem log_value {v : ℝ} (h : 0 ≤ v) :
    pathValue v = log 2 + log (cosh (v/2)) := by
  rw [pathValue,max_eq_left h,← log_mul (by norm_num) (cosh_pos _).ne',cosh_eq]
  congr 1
  ring

private theorem circuit_guard (r : Reference L c) (a : Above x) (near : Close x c)
    (i : Fin 15) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    pathValue (L - 0.012) < log 2 + log ((word i).value (seg c x s)) := by
  let F := fun t => log ((word i).value (seg c x t))
  have cut := (interpolation r near i (Play.everyShape r i) F (fun _ _ => rfl)).interpolate hs.1 hs.2
  dsimp only [F] at cut
  rw [seg_zero,seg_one] at cut
  have l := log_le_log (cosh_pos _) (r.above.2 i).le
  have h := log_le_log (cosh_pos _) (a.2 i).le
  have sep := pathSeparation r.gap
  rw [log_value (by norm_num : (0:ℝ) ≤ 3.92932)] at sep
  linarith only [cut,sep,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left h hs.1,sq_nonneg (s-1/2)]

theorem guard_length (r : Reference L c) (a : Above x) (near : Close x c)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (pos : Positive (seg c x s))
    (test : Dominates (seg c x s) u) : L-0.012 < u := by
  rcases test with ⟨nn,⟨k,hk,e⟩|⟨i,e⟩⟩
  · change c k + (x k - c k)*s ≤ u/2 at e
    linarith only [r.gap,e,mul_le_mul_of_nonneg_left (r.above.1 k hk).le (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (a.1 k hk).le hs.1]
  have p : 0 < (word i).value (seg c x s) :=
    Finset.sum_pos (fun _ _ => exp_pos _) ⟨0,Finset.mem_range.mpr (word i).ne⟩
  have upper := log_le_log p ((trace_expansion i pos).trans_le e)
  have h := circuit_guard r a near i s hs
  by_contra! low
  have k := pathMono low
  rw [log_value nn] at k
  linarith only [k,upper,h]

#print axioms guard_length
end
end Klein.Box
