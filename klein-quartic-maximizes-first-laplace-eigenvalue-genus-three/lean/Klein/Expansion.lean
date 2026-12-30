import Pfaffian
namespace Klein.Pf
set_option maxHeartbeats 2000000

abbrev Matrix := Nat → Nat → Int
def term (s : Sign) (m : Nat) : Int := if s.bit m then -1 else 1
def entry (s : Sign) (x y : Nat) : Int :=
  if cross x y then term s (oriented x y) else 0

/-- Ordinary alternating expansion, indexed from zero in the tail. -/
def pf : Nat → List Nat → Matrix → Int
  | 0, xs, _ => if xs.isEmpty then 1 else 0
  | _+1, [], _ => 0
  | k+1, x::xs, M =>
    (xs.zipIdx.map fun (y,j) =>
      M x y * (if j%2 = 0 then 1 else -1) * pf k (xs.eraseIdx j) M).sum

def Vanishes (g : List Nat) (M : Matrix) :=
  ∀ t : List Nat, t.length = 8 → t.Nodup → (∀ i ∈ t, i ∈ g) → pf 4 t M = 0

theorem term_mul (s : Sign) (x y : Nat) :
    term s (x ^^^ y) = term s x * term s y := by
  simp only [term,s.add]
  cases s.bit x <;> cases s.bit y <;> rfl

theorem total_append (s : Sign) (a b : List Nat) :
    total s (a ++ b) = total s a + total s b := by
  induction a with
  | nil => simp [total]
  | cons _ _ ih => simp [total,ih,Int.add_assoc]

theorem total_flat {α : Type} (s : Sign) (xs : List α) (f : α → List Nat) :
    total s (xs.flatMap f) = (xs.map (fun i => total s (f i))).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total_append,ih]

theorem total_map (s : Sign) (m : Nat) (xs : List Nat) :
    total s (xs.map (fun n => m ^^^ n)) = term s m * total s xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change term s (m ^^^ x) + total s (xs.map (fun n => m ^^^ n)) =
      term s m * (term s x + total s xs)
    rw [term_mul,ih,Int.mul_add]

theorem expansion (s : Sign) (k : Nat) (xs : List Nat) :
    total s (expand k xs) = pf k xs (entry s) := by
  induction k generalizing xs with
  | zero =>
    cases xs <;> simp [expand,pf,total,s.zero]
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [expand,pf,total_flat]
      congr 1
      apply List.map_congr_left
      rintro ⟨y,j⟩ _
      by_cases e : cross x y = true
      · have h : term s (j%2) = (if j%2 = 0 then 1 else -1) := by
          have h' : j%2 = 0 ∨ j%2 = 1 := by omega
          rcases h' with q|q <;> simp [q,term,s.zero,s.unit]
        simp only [e,if_true,total_map,term_mul,h,ih,entry]
      · simp [entry,e,total]

theorem namedRank (s : Sign) (g : List Nat) :
    RankSix g s ↔ Vanishes g (entry s) := by
  simp only [RankSix,Vanishes,expansion]

theorem bitSingle (b : Nat → Bool) (k n : Nat) (hk : 0 < k) (hn : k ≤ n) :
    evalBits b (2^k) n = b k := by
  have low (i : Nat) (hi : i < k) : evalBits b (2^k) i = false := by
    induction i with
    | zero => rw [evalBits,Nat.testBit_two_pow]; simp [Nat.ne_of_gt hk]
    | succ i ih =>
      rw [evalBits,ih (by omega),Nat.testBit_two_pow]
      simp [Nat.ne_of_gt hi]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [evalBits,Nat.testBit_two_pow]
    by_cases e : k = n+1
    · rw [low n (by omega)]
      simp [e]
    · rw [ih (by omega)]
      simp [e]

def encode (M : Matrix) := fromBits fun k => decide (M ((k-1)/64) ((k-1)%64) = -1)

theorem reads (M : Matrix) (x y : Nat) (h : x ≤ y) (hy : y < 64) :
    (encode M).bit (edge x y) = decide (M x y = -1) := by
  simp only [encode,fromBits,edge,Nat.min_eq_left h,Nat.max_eq_right h,Nat.shiftLeft_eq, Nat.one_mul]
  rw [bitSingle _ _ _ (by omega) (by omega)]
  rw [show (1+x*64+y-1)/64 = x by omega, show (1+x*64+y-1)%64 = y by omega]

/-- Ordinary signed skew matrix supported by the mod-2 incidence graph. -/
structure Signed (g : List Nat) (M : Matrix) : Prop where
  labels : ∀ i ∈ g, i < 64
  skew : ∀ i ∈ g, ∀ j ∈ g, M j i = - M i j
  support : ∀ i ∈ g, ∀ j ∈ g, if cross i j then M i j = 1 ∨ M i j = -1 else M i j = 0

theorem Signed.decode {g : List Nat} {M : Matrix} (a : Signed g M)
    {i j : Nat} (hi : i ∈ g) (hj : j ∈ g) : entry (encode M) i j = M i j := by
  have e := a.support i hi j hj
  unfold entry
  split
  next c =>
    rw [if_pos c] at e
    unfold oriented
    by_cases h : i > j
    · have b := a.skew i hi j hj
      rw [if_pos h, show edge i j = edge j i by simp [edge,Nat.min_comm,Nat.max_comm],
        term_mul]
      simp only [term,Sign.unit,reads M j i (Nat.le_of_lt h) (a.labels i hi), b]
      rcases e with he | he <;> rw [he] <;> decide
    · rw [if_neg h,Nat.xor_zero]
      unfold term
      rw [reads M i j (by omega) (a.labels j hj)]
      rcases e with he | he <;> rw [he] <;> decide
  next c => exact (by rw [if_neg c] at e; exact e.symm)

theorem pf_congr (k : Nat) (xs : List Nat) (a b : Matrix)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, a i j = b i j) : pf k xs a = pf k xs b := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [pf,pf]
      congr 1
      apply List.map_congr_left
      rintro ⟨y,j⟩ hy
      have h : y ∈ xs := by
        have h := List.mem_map_of_mem (f := Prod.fst) hy
        simpa using h
      have sub : ∀ v ∈ xs.eraseIdx j, v ∈ x::xs := fun v hv =>
        List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hv)
      dsimp only
      rw [e x (by simp) y (by simp [h]), ih _ (fun i hi l hl => e i (sub i hi) l (sub l hl))]

theorem Signed.toRank {g : List Nat} {M : Matrix} (a : Signed g M) (h : Vanishes g M) :
    RankSix g (encode M) := by
  rw [namedRank]
  intro t ht hn hs
  rw [pf_congr 4 t _ M (fun i hi j hj => a.decode (hs i hi) (hs j hj))]
  exact h t ht hn hs

theorem Signed.unique {g : List Nat} (u : UniqueSigns g)
    {M N : Matrix} (a : Signed g M) (b : Signed g N) (hm : Vanishes g M) (hn : Vanishes g N) :
    ∃ (v : Nat → Int) (z : Int), (∀ i, v i = 1 ∨ v i = -1) ∧ (z = 1 ∨ z = -1) ∧
      ∀ i ∈ g, ∀ j ∈ g, M i j = z * v i * v j * N i j := by
  obtain ⟨w,q,hw⟩ := u _ _ (a.toRank hm) (b.toRank hn)
  let sg (r : Bool) : Int := if r then -1 else 1
  refine ⟨fun i => sg (w i), sg q, fun i => ?_, ?_, ?_⟩
  · dsimp only; cases w i <;> decide
  · cases q <;> decide
  intro i hi j hj
  rw [← a.decode hi hj,← b.decode hi hj]
  unfold entry
  split
  next c =>
    have h := hw i hi j hj c
    simp only [oriented,term,Sign.add]
    revert h
    generalize (encode M).bit (edge i j) = m
    generalize (encode N).bit (edge i j) = n
    generalize w i = x
    generalize w j = y
    have swap (s : Sign) : s.bit (if i > j then 1 else 0) = decide (i > j) := by
      by_cases e : i > j <;> simp [e,Sign.unit,Sign.zero]
    rw [swap,swap]
    generalize decide (i > j) = rev
    cases m <;> cases n <;> cases x <;> cases y <;> cases q <;> cases rev <;> decide
  next => simp
end Klein.Pf
