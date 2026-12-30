import BoxSeven
/-! Symbolic states for the trace expansion. A state is a pair of multisets,
one for the displacements and one for the seams. A circuit is a multiset
of such states. This representation forgets the starting edge, reversals,
and the choice of numbering of the signs, while retaining multiplicities. -/
namespace Klein.Box.Tetra
open Real Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure OffsetCode where
  t : Fin 12
  h : Fin 12
  pos : Bool
  triangle : Bool
  distinguished : Bool
deriving DecidableEq

structure SeamCode where
  first : Fin 12
  second : Fin 12
  third : Fin 12
  same : Bool
deriving DecidableEq

abbrev StateCode := Multiset OffsetCode × Multiset SeamCode

def offsetCode (f : Fin 12 → Fin 12) (i m j : ℕ) : OffsetCode :=
  ⟨f (twist (edge i j)),f (cuff (edge i j)),m.testBit j,decide (i < 12),decide (i < 12 ∧ j=i%3)⟩

def seamCode (f : Fin 12 → Fin 12) (i m j : ℕ) : SeamCode :=
  let p := f (cuff (edge i j))
  let q := f (cuff (edge i (j+1)))
  ⟨min p q,max p q,f (cuff (other (edge i j) (edge i (j+1)))),
    m.testBit j == m.testBit ((j+1)%count i)⟩

def stateCode (f : Fin 12 → Fin 12) (i m : ℕ) : StateCode :=
  ⟨↑((List.range (count i)).map (offsetCode f i m)),
    ↑((List.range (count i)).map (seamCode f i m))⟩

def circuitCode (f : Fin 12 → Fin 12) (i : ℕ) : Multiset StateCode :=
  ↑((List.range (2^(count i))).map (stateCode f i))

def sameCircuits (i j a b : ℕ) : Bool :=
  !(mapsCircuit (witness i j).1 a b) ||
  decide (circuitCode (perm i j) a = circuitCode id b)

def allCircuits : Bool :=
  (List.range 12).all (fun j => (List.range j).all (fun i =>
    (List.range 15).all (fun a => (List.range 15).all (sameCircuits i j a))))

theorem codeCheck : allCircuits = true := by native_decide

theorem codeEquality {i j : ℕ} (h : i < j) (k : j < 12) {a b : Fin 15}
    (m : mapsCircuit (witness i j).1 a.val b.val = true) :
    circuitCode (perm i j) a.val = circuitCode id b.val := by
  have u := List.all_eq_true.mp codeCheck j (List.mem_range.mpr k)
  have v := List.all_eq_true.mp u i (List.mem_range.mpr h)
  have w := List.all_eq_true.mp v a.val (List.mem_range.mpr a.isLt)
  have z := List.all_eq_true.mp w b.val (List.mem_range.mpr b.isLt)
  simpa only [sameCircuits,m,Bool.not_true,Bool.false_or,decide_eq_true_eq] using z

#print axioms codeCheck

noncomputable section

def OffsetCode.eval (x : Point) (o : OffsetCode) : ℝ :=
  let w : ℝ := if o.triangle then (if o.distinguished then 1 else -1) else 0
  let s : ℝ := if o.pos then 1 else -1
  s/2 * x o.t + (s/2*w)*x o.h

def seamValue (p q r s : ℝ) : ℝ :=
  ((log (cosh ((p+s*q+r)/2)) + log (cosh ((p+s*q-r)/2))) +
    (-log (sinh p) + -log (sinh q)))/2

def SeamCode.eval (x : Point) (o : SeamCode) : ℝ :=
  seamValue (x o.first) (x o.second) (x o.third) (if o.same then 1 else -1)

def evalState (x : Point) (a : StateCode) : ℝ :=
  exp (log (1/2) + (a.1.map (OffsetCode.eval x)).sum + (a.2.map (SeamCode.eval x)).sum)

def evalCircuit (x : Point) (c : Multiset StateCode) : ℝ := (c.map (evalState x)).sum

theorem evalOffset (x : Point) (f : Fin 12 → Fin 12) (i m j : ℕ) :
    OffsetCode.eval x (offsetCode f i m j) = dot (displacement i m j) (x ∘ f) := by
  simp only [OffsetCode.eval,offsetCode,displacement,dot_add,dot_basis,Function.comp_apply,
    sign,shift,decide_eq_true_eq]
  by_cases h : i < 12 <;> simp [h]

theorem seam_swap (p q r : ℝ) (t : Bool) :
    seamValue q p r (if t then 1 else -1) = seamValue p q r (if t then 1 else -1) := by
  cases t
  · have a : cosh ((q + -1*p + r)/2) = cosh ((p + -1*q - r)/2) := by
      rw [show (q + -1*p + r)/2 = -((p + -1*q - r)/2) by ring,cosh_neg]
    have b : cosh ((q + -1*p - r)/2) = cosh ((p + -1*q + r)/2) := by
      rw [show (q + -1*p - r)/2 = -((p + -1*q + r)/2) by ring,cosh_neg]
    simp only [Bool.false_eq_true,if_false,seamValue,a,b]
    ring
  · simp only [if_true,seamValue,one_mul,add_comm q p]
    ring

theorem sorted_seam (x : Point) (i j k : Fin 12) (t : Bool) :
    seamValue (x (min i j)) (x (max i j)) (x k) (if t then 1 else -1) =
    seamValue (x i) (x j) (x k) (if t then 1 else -1) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]; exact seam_swap _ _ _ _

theorem same_sign (m j k : ℕ) :
    (if m.testBit j == m.testBit k then (1:ℝ) else -1) = sign m j * sign m k := by
  unfold sign
  cases m.testBit j <;> cases m.testBit k <;> norm_num

theorem evalSeam (x : Point) (f : Fin 12 → Fin 12) (i m j : ℕ) :
    SeamCode.eval x (seamCode f i m j) = (link i m j).value (x ∘ f) := by
  simp only [SeamCode.eval,seamCode,sorted_seam]
  rw [same_sign]
  rfl

theorem evalStateCode (x : Point) (f : Fin 12 → Fin 12) (i m : ℕ) :
    evalState x (stateCode f i m) = exp ((route i m).value (x ∘ f)) := by
  have h (L : List ℕ) :
      (L.map fun j => dot (displacement i m j) (x ∘ f)).sum =
      dot (L.map (displacement i m)).sum (x ∘ f) := by
    induction L with
    | nil => simp [dot]
    | cons j L ih => simp only [List.map_cons,List.sum_cons,ih,dot_add]
  simp only [Function.comp_def] at h
  simp only [evalState,stateCode,Multiset.map_coe,Multiset.sum_coe,List.map_map,
    Function.comp_def,evalOffset,evalSeam,Route.value,route,h]

theorem evalCircuitCode (x : Point) (f : Fin 12 → Fin 12) (a : Fin 15) :
    evalCircuit x (circuitCode f a.val) = (word a).value (x ∘ f) := by
  have h (n : ℕ) (u : ℕ → ℝ) : ((List.range n).map u).sum = ∑ i ∈ range n, u i := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,
        List.map_singleton,List.sum_singleton,ih,sum_range_succ]
  simp only [evalCircuit,circuitCode,Multiset.map_coe,Multiset.sum_coe,List.map_map,
    Function.comp_def,evalStateCode,h,Word.value,word]

theorem covariant (x : Point) : Covariant x := by
  intro i j h k a b m
  have e := congrArg (evalCircuit x) (codeEquality (a:=a) (b:=b) h k m)
  rw [evalCircuitCode,evalCircuitCode] at e
  exact e

#print axioms evalStateCode
#print axioms covariant
end
end Klein.Box.Tetra
