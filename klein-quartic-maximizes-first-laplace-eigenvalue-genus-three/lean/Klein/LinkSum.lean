import LinkOps
import LinkFactor

/-! The loop runs over the same 79 modes for each of eight coordinates.
A finite coordinate uses the two powers of the seventh root of unity.
The infinity coordinate retains precisely the extra modes at multiples
of seven. The two amplitudes multiply opposite analytic continuations. -/
namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private def atInfinity (i : ℕ) := (modes[i]?.getD (0,false)).2
private def active (k i : ℕ) := atInfinity i == (k==7)
private def factor (r : Bool) (k i : ℕ) : Ball :=
  amplitude i * (if atInfinity i then 1 else
    (Ball.param 6).pow ((freq i * (if r then 7-k else k))%7))

private def update (es : Array Field) (k : ℕ) (out : Field) (i : ℕ) : Field :=
  if active k i then
    out.plus ((es[freq i]?.getD default).project (factor false k i) (factor true k i))
  else out

private def collected (es : Array Field) (k r : Nat) : Field :=
  (List.range' 0 r).foldl (update es k) ⟨#[],#[],#[]⟩

private theorem more (es : Array Field) (k r : Nat) :
    collected es k (r+1) = update es k (collected es k r) r := by
  unfold collected
  rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
  rfl

private theorem assembled (es : Array Field) (k : Nat) :
    sumModes es k = collected es k 79 := by
  have e : sumModes es k = collected es k modes.length := by
    simp only [sumModes, Std.Range.forIn_eq_forIn_range',pure_bind,Std.Range.size,
      Nat.sub_zero,Nat.div_one,Nat.add_sub_cancel,← apply_ite,List.forIn_pure_yield_eq_foldl]
    rfl
  rw [e,data_lengths.1]

private theorem factor_ok (r : Bool) (k i : ℕ) (h : active k i = true) :
    exactValue calibrated (factor r k i) = exactAmplitude i * Trial.vector r k i := by
  have e : Trial.vector r k i =
      if active k i then (if atInfinity i then 1 else
        parameters 6 ^ ((freq i * (if r then 7-k else k)) % 7)) else 0 := rfl
  rw [e,if_pos h,factor,exact_mul,mode_amplitude]
  split
  · rw [read_one_fixed]
    rfl
  · rw [read_pow_fixed,exact_param]
    rfl

private def block (t : EdgeTrace) (d : Bool) (i : ℕ) (y : ℂ) : ℂ :=
  t.a i * single t.path d (freq i) y + t.b i * single t.path.flip d (freq i) y

private theorem absent (s k i : ℕ) (normal d : Bool) (h : ¬ active k i = true) (y : ℂ) :
    block (Trial.trace s k normal) d i y = 0 := by
  have v (r : Bool) : Trial.vector r k i = 0 := by
    change (if active k i then (if atInfinity i then 1 else
      parameters 6 ^ ((freq i * (if r then 7-k else k)) % 7)) else 0) = 0
    rw [if_neg h]
  simp only [block,Trial.trace,EdgeTrace.ofPhases,v,mul_zero,zero_mul,add_zero]

private theorem block_sum (t : EdgeTrace) (d : Bool) (y : ℂ) :
    (∑ i ∈ range 79, block t d i y) = t.field d y := by
  unfold EdgeTrace.field Slice.component
  apply sum_congr rfl
  intro i _
  unfold block single
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold Slice.modePair
  ring

private theorem pick_plus (a b : Field) (n d : Bool) :
    pick (a.plus b) n d = addP (pick a n d) (pick b n d) := by
  cases d <;> cases n <;> rfl

private theorem pick_project (a b : Ball) (x : Field) (n d : Bool) :
    pick (x.project a b) n d =
      addP (scale a (pick x n d)) (scale b (barP (pick x n d))) := by
  cases d <;> cases n <;> rfl

private def table (s : ℕ) : Array Field := Array.ofFn fun m : Fin 69 => oneEntry s m

private theorem table_get (s i : ℕ) (hi : i < 79) :
    (table s)[freq i]?.getD default = oneEntry s (freq i) := by
  have u : freq i < 69 := Nat.lt_succ_of_le (bounds i hi).2.2.1
  simp only [table,Array.getElem?_ofFn,dif_pos u,Option.getD]

private theorem fields_get (s k : ℕ) (hk : k < 8) :
    (edgeFields (edge s))[k]?.getD default = sumModes (table s) k := by
  simp only [edgeFields,Array.getElem?_ofFn,dif_pos hk,Option.getD]
  rfl

private theorem mode_enc (e : EntryOK) (s k i : ℕ) (hi : i < 79)
    (normal d : Bool) (ha : active k i = true) :
    Enc (pick (((table s)[freq i]?.getD default).project
      (factor false k i) (factor true k i)) normal d)
      (block (Trial.trace s k normal) d i) := by
  rw [pick_project,table_get s i hi]
  have hm := (bounds i hi).2.2.1
  have a := e s (freq i) hm normal d
  have b := a.bar (single_analytic (Slice.mirror s normal).flip d (freq i) hm)
    (single_conj (Slice.mirror_reflected s normal) d (freq i))
  apply ((a.scale_by (factor false k i)).add (b.scale_by (factor true k i))).congr
  intro y
  rw [factor_ok false k i ha,factor_ok true k i ha]
  rfl

private theorem collected_enc (e : EntryOK) (s k : ℕ) (normal d : Bool)
    (r : ℕ) (hr : r ≤ 79) :
    Enc (pick (collected (table s) k r) normal d)
      (fun y => ∑ i ∈ range r, block (Trial.trace s k normal) d i y) := by
  induction r with
  | zero =>
    simp only [sum_range_zero]
    cases normal <;> cases d <;> exact enc_empty
  | succ i ih =>
    rw [more,update]
    have hi := Nat.lt_of_succ_le hr
    have z := ih hi.le
    split
    · rename_i ha
      rw [pick_plus]
      apply (z.add (mode_enc e s k i hi normal d ha)).congr
      intro y
      rw [sum_range_succ]
    · rename_i ha
      apply z.congr
      intro y
      rw [sum_range_succ,absent s k i normal d ha,add_zero]

theorem trace_enc (e : EntryOK) (s k : ℕ) (hk : k < 8) (normal d : Bool) :
    Enc (pick ((edgeFields (edge s))[k]?.getD default) normal d)
      ((Trial.trace s k normal).field d) := by
  rw [fields_get s k hk,assembled]
  exact (collected_enc e s k normal d 79 le_rfl).congr (block_sum _ _)

private theorem side_index (i : ℕ) (hi : i < 8) : ((side 2).perm i).1 < 8 := by
  have e : ∀ j : Fin 8, ((side 2).perm j).1 < 8 := by decide
  exact e ⟨i,hi⟩

theorem jump_enc (e : EntryOK) (b : Bool) (i : ℕ) (hi : i < 8) :
    Enc (jump (edgeFields (edge 2)) b i) ((Trial.jumpFields b i).value b) := by
  have x := trace_enc e 2 ((side 2).perm i).1 (side_index i hi) b b
  have y := (trace_enc e 2 i hi b b).scale_by ((Ball.param 5).pow ((side 2).perm i).2)
  cases b
  · apply (x.sub y).congr
    intro z
    rw [read_pow_fixed,exact_param]
    simp only [Trial.jumpFields,JumpFields.value,Trial.signedPhase,Bool.false_eq_true,
      if_false,neg_mul,sub_eq_add_neg]
  · apply (x.add y).congr
    intro z
    rw [read_pow_fixed,exact_param]
    rfl

theorem identify_jump (e : EntryOK) : Trial.JumpIdentification := by
  intro b i hi k hk
  have h : compute.fields = edgeFields (edge 2) := rfl
  change _ = row calibrated (jump compute.fields b i) k
  rw [h]
  exact ((jump_enc e b i hi).coeff k hk).symm

#print axioms trace_enc
#print axioms identify_jump
end
end Klein.Column
