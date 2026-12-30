import LinkCore

/-! Reading the projective transport loops backwards. For a fixed output
entry, exactly one pair of source indices can write that entry. The two
fold invariants below also track the size of the allocated output. -/
namespace Klein.Column
noncomputable section
set_option maxHeartbeats 750000
open Trial

private def place (g : G) (m : Mat) (k : ℕ) (out : Mat) (l : ℕ) : Mat :=
  out.set! (8*(g.perm k).1+(g.perm l).1)
    ((Ball.param 5).pow (((g.perm k).2+3-(g.perm l).2)%3) * mat m k l)

private def line (g : G) (m : Mat) (cs : List ℕ) (out : Mat) (k : ℕ) : Mat :=
  cs.foldl (place g m k) out

private theorem grid (g : G) (m : Mat) :
    transport g m = (List.range 8).foldl (line g m (List.range 8)) (Array.replicate 64 0) := by
  simp only [transport, Std.Range.forIn_eq_forIn_range', pure_bind,
    List.forIn_pure_yield_eq_foldl, Std.Range.size, Nat.sub_zero, Nat.div_one,
    ← List.range_eq_range']
  rfl

private def pulled (g : G) (m : Mat) (i j : ℕ) : Ball :=
  (Ball.param 5).pow (backward g i j).2.2 *
    mat m (backward g i j).1 (backward g i j).2.1

section
variable (g : G) (hg : g ∈ actions) (m : Mat) (i j : ℕ) (hi : i < 8) (hj : j < 8)
include hg hi hj

private theorem place_read (k l : ℕ) (hk : k < 8) (hl : l < 8)
    (out : Mat) (ho : out.size = 64) :
    mat (place g m k out l) i j =
      if inverseIndex g i = k ∧ inverseIndex g j = l then pulled g m i j else mat out i j := by
  have a := validAction g hg k hk
  have b := validAction g hg l hl
  have p := validAction g hg i hi
  have q := validAction g hg j hj
  split
  next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    have fin : 8*i+j < out.size := by omega
    simp only [mat, polyCoeff, place, Array.set!_eq_setIfInBounds, p.2.1, q.2.1,
      Array.getElem?_setIfInBounds_self_of_lt fin, Option.getD]
    rfl
  next ne =>
    have z : 8*(g.perm k).1+(g.perm l).1 ≠ 8*i+j := by
      intro t
      have e : (g.perm k).1 = i := by omega
      have f : (g.perm l).1 = j := by omega
      exact ne ⟨e ▸ a.2.2.2, f ▸ b.2.2.2⟩
    simp only [mat, polyCoeff, place, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne z]

private theorem columns_read (k : ℕ) (hk : k < 8) (cols : List ℕ)
    (hc : ∀ l ∈ cols, l < 8) (out : Mat) (ho : out.size = 64) :
    let z := cols.foldl (place g m k) out
    z.size = 64 ∧ mat z i j =
      if inverseIndex g i = k ∧ inverseIndex g j ∈ cols then pulled g m i j else mat out i j := by
  induction cols generalizing out with
  | nil => simp [ho]
  | cons l ls ih =>
    have h := place_read g hg m i j hi hj k l hk (hc _ (by simp)) out ho
    have r := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      (place g m k out l) (by simp [place,ho])
    refine ⟨r.1, ?_⟩
    simp only [List.foldl_cons,r.2,h,List.mem_cons]
    by_cases p : inverseIndex g i = k
    · by_cases q : inverseIndex g j = l <;> simp [p,q]
    · simp [p]

private theorem rows_read (cs : List ℕ) (hc : ∀ l ∈ cs, l < 8)
    (hjc : inverseIndex g j ∈ cs) (rows : List ℕ) (hr : ∀ k ∈ rows, k < 8)
    (out : Mat) (ho : out.size = 64) :
    let z := rows.foldl (line g m cs) out
    z.size = 64 ∧ mat z i j =
      if inverseIndex g i ∈ rows then pulled g m i j else mat out i j := by
  induction rows generalizing out with
  | nil => simp [ho]
  | cons k ks ih =>
    have h := columns_read g hg m i j hi hj k (hr _ (by simp)) cs hc out ho
    have r := ih (fun u hu => hr u (List.mem_cons_of_mem _ hu)) (line g m cs out k) h.1
    refine ⟨r.1, ?_⟩
    have l : mat (line g m cs out k) i j =
        if inverseIndex g i = k then pulled g m i j else mat out i j := by
      simpa only [line,hjc,and_true] using h.2
    simp only [List.foldl_cons,r.2,l,List.mem_cons]
    by_cases p : inverseIndex g i = k <;> simp [p]

private theorem read_grid (cs : List ℕ) (hc : ∀ l ∈ cs, l < 8)
    (hic : inverseIndex g i ∈ cs) (hjc : inverseIndex g j ∈ cs) :
    mat (cs.foldl (line g m cs) (Array.replicate 64 0)) i j = pulled g m i j := by
  have r := rows_read g hg m i j hi hj cs hc hjc cs hc (Array.replicate 64 0) (by simp)
  exact r.2.trans (if_pos hic)

end

private theorem read_fifth (n : ℕ) :
    exactValue calibrated ((Ball.param 5).pow n) = parameters 5 ^ n := by
  induction n with
  | zero =>
    rw [Ball.pow,pow_zero]
    change exactValue calibrated (Ball.lit D 0) = 1
    rw [lit_coordinate]
    apply Complex.ext <;> simp [div_self positiveD.ne']
  | succ n ih => rw [Ball.pow,exact_mul,ih,exact_param,pow_succ]

theorem transport_entry (g : G) (hg : g ∈ Trial.actions) (m : Mat) (i j : ℕ)
    (hi : i < 8) (hj : j < 8) :
    exactValue calibrated (mat (transport g m) i j) =
      parameters 5 ^ (Trial.backward g i j).2.2 *
        exactValue calibrated (mat m (Trial.backward g i j).1 (Trial.backward g i j).2.1) := by
  have p := read_grid g hg m i j hi hj (List.range 8) (fun _ hk => List.mem_range.mp hk)
    (List.mem_range.mpr (validAction g hg i hi).1) (List.mem_range.mpr (validAction g hg j hj).1)
  have q : mat (transport g m) i j = pulled g m i j :=
    (congrArg (fun z => mat z i j) (grid g m)).trans p
  exact (congrArg (exactValue calibrated) q).trans (by rw [pulled, exact_mul, read_fifth])

private def accumulate (signed : Bool) (m a : Mat) (g : G) :=
  if signed && !g.sign then subP a (transport g m) else addP a (transport g m)

private def contribution (signed : Bool) (m : Mat) (i j : ℕ) (g : G) :=
  Trial.signedPhase (!signed || g.sign) (Trial.backward g i j).2.2 *
    exactValue calibrated (mat m (Trial.backward g i j).1 (Trial.backward g i j).2.1)

private theorem read_accumulate (signed : Bool) (m a : Mat) (i j : ℕ)
    (hi : i < 8) (hj : j < 8) (g : G) (hg : g ∈ actions) :
    exactValue calibrated (mat (accumulate signed m a g) i j) =
    exactValue calibrated (mat a i j) + contribution signed m i j g := by
  have ad : exactValue calibrated (mat (addP a (transport g m)) i j) =
      exactValue calibrated (mat a i j) + exactValue calibrated (mat (transport g m) i j) :=
    row_add calibrated a _ _
  have sb : exactValue calibrated (mat (subP a (transport g m)) i j) =
      exactValue calibrated (mat a i j) - exactValue calibrated (mat (transport g m) i j) :=
    row_sub calibrated a _ _
  cases signed <;> cases hs : g.sign <;>
    simp [accumulate, contribution, hs, ad, sb, transport_entry g hg m i j hi hj,
      Trial.signedPhase, sub_eq_add_neg]

private theorem read_fold (l : List G) (hl : ∀ g ∈ l, g ∈ actions) (signed : Bool)
    (m : Mat) (i j : ℕ) (hi : i < 8) (hj : j < 8) (a : Mat) :
    exactValue calibrated (mat (l.foldl (accumulate signed m) a) i j) =
      exactValue calibrated (mat a i j) + (l.map (contribution signed m i j)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),
      read_accumulate signed m a i j hi hj g (hl _ (by simp)), List.map_cons, List.sum_cons,
      add_assoc]

theorem transport_sum (l : List G) (hl : ∀ g ∈ l, g ∈ Trial.actions) (signed : Bool)
    (m : Mat) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    exactValue calibrated (mat (transportSum l signed m) i j) =
      (l.map (fun g => Trial.signedPhase (!signed || g.sign) (Trial.backward g i j).2.2 *
        exactValue calibrated (mat m (Trial.backward g i j).1 (Trial.backward g i j).2.1))).sum := by
  have z : exactValue calibrated (mat (Array.replicate 64 0) i j) = 0 := by
    have h : 8*i+j < 64 := by omega
    have e : mat (Array.replicate 64 0) i j = 0 := by
      simp [mat,polyCoeff,Array.getElem?_replicate,h]
    rw [e]
    change exactValue calibrated (Ball.lit 0 0) = 0
    rw [lit_coordinate]
    apply Complex.ext <;> simp
  have r := read_fold l hl signed m i j hi hj (Array.replicate 64 0)
  rw [z, zero_add] at r
  exact r

#print axioms transport_entry
#print axioms transport_sum
end
end Klein.Column
