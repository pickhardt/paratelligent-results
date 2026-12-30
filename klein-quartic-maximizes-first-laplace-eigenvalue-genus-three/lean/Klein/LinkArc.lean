import LinkOps
import KAnalyticArcTaylor
namespace Klein.Column
open Ball
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section

private def rateC := -(param 10) * param 4 * half
private def stepC (s : MProd Ball P) (k : ℕ) : MProd Ball P :=
  let c := (rateC*s.fst).div k
  ⟨c,s.snd.push c⟩
private def runC (n : ℕ) := (List.range' 0 n).foldl stepC ⟨param 7,#[param 7]⟩

private theorem runC_step (n : ℕ) : runC (n+1) = stepC (runC n) n := by
  unfold runC
  rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
  rfl

private theorem cw_loop : cw rateC = (runC (depth-1)).snd := by
  simp only [cw,Std.Range.forIn_eq_forIn_range',pure_bind,List.forIn_pure_yield_eq_foldl,
    Std.Range.size,Nat.sub_zero,Nat.div_one]
  rfl

private theorem runC_val (n : ℕ) : exactValue calibrated (runC n).fst =
    diskCoeff Slice.circularExp n := by
  induction n with
  | zero =>
    change exactValue calibrated (param 7) = _
    rw [exact_param,Slice.circular_seed]
  | succ n ih =>
    rw [runC_step,Slice.circular_step]
    simp only [stepC,rateC,exact_div,exact_mul,exact_neg,exact_param,read_half_fixed,ih]

private theorem runC_entries (n : ℕ) : (runC n).snd.size = n+1 ∧
    ∀ k ≤ n, row calibrated (runC n).snd k = diskCoeff Slice.circularExp k := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact runC_val 0
  | succ n ih =>
    have eq := runC_val (n+1)
    rw [runC_step] at eq ⊢
    refine ⟨by simp only [stepC,Array.size_push,ih.1],?_⟩
    intro k hk
    simp only [stepC,row,polyCoeff,Array.getElem?_push,ih.1]
    split
    · rename_i h
      subst k
      exact eq
    · exact ih.2 k (by omega)

theorem enc_arc : Enc (cw (-(param 10) * param 4 * half)) Slice.circularExp := by
  have rate : ‖-(Complex.I * angle)‖ ≤ 0.075 := by
    simpa only [norm_neg,norm_mul,Complex.norm_I,one_mul] using Slice.boundU
  have a : EdgeAnalytic Slice.circularExp 2 := by
    simpa only [one_mul] using Slice.vel_bound rate (d:=1) (by simp)
  refine ⟨2,a,?_⟩
  change ∀ i < depth, row calibrated (cw rateC) i = _
  rw [cw_loop]
  exact fun i hi => (runC_entries (depth-1)).2 i (by omega)

private theorem center_one : iteratedDeriv 1 Slice.center = fun _ => (1:ℂ)/2 := by
  rw [iteratedDeriv_one]
  funext z
  exact (((hasDerivAt_const z (1:ℂ)).add (hasDerivAt_id' z)).div_const 2).deriv.trans
    (by norm_num)

private theorem center_two (n : ℕ) : iteratedDeriv (n+2) Slice.center = fun _ => 0 := by
  induction n with
  | zero => rw [show 0+2=1+1 by decide,iteratedDeriv_succ,center_one]; simp
  | succ n ih => rw [iteratedDeriv_succ,ih]; simp

theorem enc_center : Enc #[half,half] Slice.center := by
  refine ⟨_,Slice.center_bound,fun i _ => ?_⟩
  rw [Slice.center_bound.taylor,taylorCoeff]
  match i with
  | 0 =>
    change exactValue calibrated half = _
    rw [read_half_fixed,iteratedDeriv_zero]
    simp [Slice.center]
  | 1 =>
    change exactValue calibrated half = _
    rw [read_half_fixed,center_one]
    simp
  | n+2 =>
    rw [row_end _ _ _ (by simp),center_two,zero_div]

theorem enc_edge_z (s : ℕ) : Enc (edge s).z (Slice.mirror s false).z := by
  by_cases h : s = 0
  · simp only [edge,Slice.mirror,h,if_true]
    exact (enc_center.scale_by (param 3 * param 8)).congr fun y => by
      rw [exact_mul,exact_param,exact_param]; rfl
  by_cases k : s = 1
  · simp only [edge,Slice.mirror,if_neg h,if_pos k]
    exact (enc_center.scale_by (param 2)).congr fun y => by
      simp [Slice.straight,Slice.line,exact_param,parameters,geoPhase]
  · simp only [edge,Slice.mirror,if_neg h,if_neg k]
    exact ((enc_singleton (param 0)).sub (enc_arc.scale_by (param 1))).congr fun y => by
      rw [exact_param,exact_param]; rfl

theorem enc_edge_d (s : ℕ) : Enc (edge s).d (Slice.mirror s false).d := by
  by_cases h : s = 0
  · simp only [edge,Slice.mirror,h,if_true]
    exact (enc_singleton (param 8)).congr fun y => by
      simp [Slice.straight,Slice.line,Slice.rotate,parameters]
  by_cases k : s = 1
  · simp only [edge,Slice.mirror,if_neg h,if_pos k]
    exact enc_one.congr fun y => by
      simp [Slice.straight,Slice.line,Slice.rotate,geoPhase]
  · simp only [edge,Slice.mirror,if_neg h,if_neg k]
    exact (enc_arc.scale_by (param 10)).congr fun y => by
      simp [Slice.circular,Slice.arc,Slice.rotate,parameters,Slice.circularExp]

theorem edge_speed (s : ℕ) : exactValue calibrated (edge s).speed = Slice.speed s := by
  unfold edge Slice.speed
  split <;> simp only [exact_param,exact_mul,parameters]
  split <;> simp only [exact_param,exact_mul,parameters]

#print axioms enc_edge_z
#print axioms enc_edge_d
end
end Klein.Column
