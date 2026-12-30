import TreeIndices
import BoxPairs
/-! Reduction to seven trees, with only the geometric relabeling identity
supplied as symmetry input. The finite part is checked on all 66 pairs. -/

namespace Klein.Box.Tetra
open Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
noncomputable section

def mapsCircuit (p : List ℕ) (a b : ℕ) : Bool :=
  if a < 12 then b < 12 && mapsTriangle p a b
  else b ≥ 12 &&
    (List.range 4).all (fun i => (List.range 4).any (fun j => mapsEdge p (edge a i) (edge b j)))

def actions : List (List ℕ × List ℕ) :=
  [([3,1,5,0,4,2],[1,0,2,9,11,10,6,8,7,3,5,4,12,14,13]),
   ([1,3,5,0,2,4],[2,0,1,6,8,7,9,11,10,3,4,5,13,14,12]),
   ([3,0,4,1,5,2],[1,2,0,9,10,11,3,5,4,6,8,7,14,12,13]),
   ([0,4,3,2,1,5],[3,5,4,0,2,1,11,10,9,8,7,6,12,13,14]),
   ([3,0,4,1,5,2],[1,2,0,9,10,11,3,5,4,6,8,7,14,12,13]),
   ([0,4,3,2,1,5],[3,5,4,0,2,1,11,10,9,8,7,6,12,13,14]),
   ([4,0,3,2,5,1],[4,5,3,11,10,9,0,2,1,8,6,7,14,13,12]),
   ([4,0,3,2,5,1],[4,5,3,11,10,9,0,2,1,8,6,7,14,13,12]),
   ([4,0,3,2,5,1],[4,5,3,11,10,9,0,2,1,8,6,7,14,13,12]),
   ([4,2,5,0,3,1],[4,3,5,11,9,10,8,6,7,0,2,1,13,14,12]),
   ([0,3,4,1,2,5],[0,2,1,3,5,4,9,10,11,6,7,8,13,12,14]),
   ([3,0,4,1,5,2],[1,2,0,9,10,11,3,5,4,6,8,7,14,12,13]),
   ([2,0,1,4,5,3],[5,4,3,8,7,6,0,1,2,11,9,10,14,12,13]),
   ([2,4,5,0,1,3],[5,3,4,8,6,7,11,9,10,0,1,2,12,14,13]),
   ([4,0,3,2,5,1],[4,5,3,11,10,9,0,2,1,8,6,7,14,13,12]),
   ([1,5,3,2,0,4],[6,8,7,2,0,1,10,11,9,5,4,3,14,13,12]),
   ([3,1,5,0,4,2],[1,0,2,9,11,10,6,8,7,3,5,4,12,14,13]),
   ([1,5,3,2,0,4],[6,8,7,2,0,1,10,11,9,5,4,3,14,13,12]),
   ([1,2,0,5,3,4],[6,7,8,2,1,0,5,4,3,10,11,9,13,14,12]),
   ([4,2,5,0,3,1],[4,3,5,11,9,10,8,6,7,0,2,1,13,14,12]),
   ([2,4,5,0,1,3],[5,3,4,8,6,7,11,9,10,0,1,2,12,14,13]),
   ([5,1,3,2,4,0],[7,8,6,10,11,9,2,0,1,5,3,4,12,13,14]),
   ([5,1,3,2,4,0],[7,8,6,10,11,9,2,0,1,5,3,4,12,13,14]),
   ([5,1,3,2,4,0],[7,8,6,10,11,9,2,0,1,5,3,4,12,13,14]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([2,1,0,5,4,3],[8,7,6,5,4,3,2,1,0,10,9,11,12,14,13]),
   ([3,1,5,0,4,2],[1,0,2,9,11,10,6,8,7,3,5,4,12,14,13]),
   ([1,3,5,0,2,4],[2,0,1,6,8,7,9,11,10,3,4,5,13,14,12]),
   ([2,5,4,1,0,3],[8,6,7,5,3,4,10,9,11,2,1,0,14,12,13]),
   ([4,2,5,0,3,1],[4,3,5,11,9,10,8,6,7,0,2,1,13,14,12]),
   ([2,5,4,1,0,3],[8,6,7,5,3,4,10,9,11,2,1,0,14,12,13]),
   ([2,5,4,1,0,3],[8,6,7,5,3,4,10,9,11,2,1,0,14,12,13]),
   ([5,1,3,2,4,0],[7,8,6,10,11,9,2,0,1,5,3,4,12,13,14]),
   ([3,5,1,4,0,2],[9,11,10,1,0,2,7,8,6,4,5,3,14,12,13]),
   ([3,5,1,4,0,2],[9,11,10,1,0,2,7,8,6,4,5,3,14,12,13]),
   ([3,5,1,4,0,2],[9,11,10,1,0,2,7,8,6,4,5,3,14,12,13]),
   ([3,4,0,5,1,2],[9,10,11,1,2,0,4,5,3,7,8,6,12,14,13]),
   ([4,2,5,0,3,1],[4,3,5,11,9,10,8,6,7,0,2,1,13,14,12]),
   ([2,4,5,0,1,3],[5,3,4,8,6,7,11,9,10,0,1,2,12,14,13]),
   ([3,5,1,4,0,2],[9,11,10,1,0,2,7,8,6,4,5,3,14,12,13]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([2,5,4,1,0,3],[8,6,7,5,3,4,10,9,11,2,1,0,14,12,13]),
   ([5,3,1,4,2,0],[10,11,9,7,8,6,1,0,2,4,3,5,13,12,14]),
   ([5,3,1,4,2,0],[10,11,9,7,8,6,1,0,2,4,3,5,13,12,14]),
   ([5,3,1,4,2,0],[10,11,9,7,8,6,1,0,2,4,3,5,13,12,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([5,4,2,3,1,0],[10,9,11,7,6,8,4,3,5,1,0,2,12,13,14]),
   ([4,3,0,5,2,1],[11,10,9,4,5,3,1,2,0,7,6,8,13,14,12]),
   ([3,1,5,0,4,2],[1,0,2,9,11,10,6,8,7,3,5,4,12,14,13]),
   ([1,3,5,0,2,4],[2,0,1,6,8,7,9,11,10,3,4,5,13,14,12]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([5,2,4,1,3,0],[7,6,8,10,9,11,5,3,4,2,0,1,13,12,14]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([4,5,2,3,0,1],[11,9,10,4,3,5,7,6,8,1,2,0,14,13,12]),
   ([5,3,1,4,2,0],[10,11,9,7,8,6,1,0,2,4,3,5,13,12,14])]

def action (i j : ℕ) := actions[j*(j-1)/2+i]?.getD ([],[])

def edgeMap (i j k : ℕ) := (action i j).1[k]?.getD 6

def wordMap (i j k : ℕ) := (action i j).2[k]?.getD 15

def consistent (i j : ℕ) : Bool :=
  let w := witness i j
  representatives.contains w.2 && w.2 < 12 && w.2 != 0 &&
  (List.range 6).all (fun k => edgeMap i j k < 6 &&
    mapsEdge w.1 k (edgeMap i j k) &&
    (List.range 6).any (fun l => edgeMap i j l == k)) &&
  (List.range 15).all (fun k => wordMap i j k < 15 &&
    mapsCircuit w.1 k (wordMap i j k) &&
    (k == 0 || k == w.2 || (wordMap i j k != i && wordMap i j k != j)))

theorem all_actions : (List.range 12).all (fun j =>
    (List.range j).all (fun i => consistent i j)) = true := by
  decide +kernel

theorem checked {i j : ℕ} (h : i < j) (k : j < 12) : consistent i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp all_actions j (List.mem_range.mpr k))
    i (List.mem_range.mpr h)

def perm (i j : ℕ) (k : Fin 12) : Fin 12 :=
  if k.val < 6 then cuff (edgeMap i j k.val) else twist (edgeMap i j (k.val-6))

theorem half (i j : ℕ) (k : Fin 12) : (perm i j k).val < 6 ↔ k.val < 6 := by
  unfold perm cuff twist
  split <;> simp only <;> omega

def Covers (i j : ℕ) : Prop := ∀ k : Fin 12, ∃ l : Fin 12, perm i j l = k

theorem onto {i j : ℕ} (h : i < j) (k : j < 12) : Covers i j := by
  have c := checked h k
  simp only [consistent,Bool.and_eq_true] at c
  have f (v : ℕ) (hv : v < 6) : ∃ l < 6, edgeMap i j l = v := by
    have t := List.all_eq_true.mp c.1.2 v (List.mem_range.mpr hv)
    simp only [Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at t
    exact t.2
  intro v
  by_cases e : v.val < 6
  · obtain ⟨l,hl,q⟩ := f v.val e
    refine ⟨⟨l,by omega⟩,?_⟩
    apply Fin.ext
    simp [perm,hl,q,cuff,Nat.mod_eq_of_lt e]
  · obtain ⟨l,hl,q⟩ := f (v.val-6) (by omega)
    refine ⟨⟨l+6,by omega⟩,?_⟩
    apply Fin.ext
    simp [perm,q,twist]
    omega

def Covariant (x : Point) : Prop :=
  ∀ i j : ℕ, i < j → j < 12 → ∀ a b : Fin 15,
    mapsCircuit (witness i j).1 a.val b.val = true →
    (word a).value (x ∘ perm i j) = (word b).value x

def Seven : Prop := ∀ (m : Fin 12) (_ : m.val ∈ representatives) (d : (0:Fin 12) ≠ m),
  (chart 0 m d).Tree binary (root binary)

theorem roughPerm {x : Point} (r : Rough x binary) (i j : ℕ) :
    Rough (x ∘ perm i j) binary := by
  intro k
  have b := r (perm i j k)
  simp only [binary,half,Function.comp_apply] at b ⊢
  exact b

theorem reduce {x : Point} {p q : Fin 12} {d : p ≠ q} (h : p.val < q.val)
    (a : (chart p q d).admissible x) (v : Covariant x) :
    ∃ (m : Fin 12) (e : (0:Fin 12) ≠ m), m.val ∈ representatives ∧
      (chart 0 m e).admissible (x ∘ perm p.val q.val) := by
  have t := checked h q.isLt
  simp only [consistent,Bool.and_eq_true,List.contains_iff,decide_eq_true_eq,bne_iff_ne] at t
  obtain ⟨⟨⟨⟨mem,lt⟩,ne⟩,_⟩,f⟩ := t
  let m : Fin 12 := ⟨(witness p.val q.val).2,lt⟩
  have e : (0 : Fin 12) ≠ m := by
    intro u
    exact ne (congrArg Fin.val u.symm)
  refine ⟨m,e,mem,?_⟩
  intro k
  have g := List.all_eq_true.mp f k.val (List.mem_range.mpr k.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at g
  obtain ⟨⟨l,matchk⟩,remain⟩ := g
  let z : Fin 15 := ⟨wordMap p.val q.val k.val,l⟩
  have id := v _ _ h q.isLt k z matchk
  change Real.cosh 1.964659 ≤ (word k).value _ ∧
    ((chart 0 m e).retained k → (word k).value _ ≤ Real.cosh 2.095001)
  rw [id]
  refine ⟨(a z).1, fun r => (a z).2 ?_⟩
  rcases remain with (r₁|r₂)|r₃
  · exact (r.1 r₁).elim
  · exact (r.2 r₂).elim
  · exact r₃

theorem seven_close {x c : Point} {p q : Fin 12} {d : p ≠ q} (h : p.val < q.val)
    (a : (chart p q d).admissible x) (v : Covariant x) (r : Rough x binary)
    (rounding : ∀ i, |binary i-c i| ≤ 0.00000004) (trees : Seven) :
    Close x c := by
  obtain ⟨m,e,l,f⟩ := reduce h a v
  have g := ((chart 0 m e).cover (trees m l e)).sound f (roughPerm r _ _).inside
  intro k
  obtain ⟨s,hs⟩ := onto h q.isLt k
  have k' := (half p.val q.val s).symm
  rw [hs] at k'
  have u := g s
  simp only [Function.comp_apply,hs,binary,goalRadius,k'] at u
  have z : |x k-binary k| ≤ goalRadius k := u
  apply (abs_sub_le (x k) (binary k) (c k)).trans
  exact (add_le_add z (rounding k)).trans (by unfold goalRadius; split <;> norm_num)

#print axioms all_actions
#print axioms seven_close
end
end Klein.Box.Tetra
