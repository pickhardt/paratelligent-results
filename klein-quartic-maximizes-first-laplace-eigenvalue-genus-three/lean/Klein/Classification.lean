import Transport
import Leaves0
import Leaves1
import Leaves2
import Leaves7
import Leaves8
import Leaves9

namespace Klein.Pf
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def flags := (List.range 64).filter (fun i =>
  let p := i >>> 3
  let x := i &&& 7
  p != 0 && x != 0 && !cross (p <<< 3) x)
def deletion (n : Nat) := flags.erase 10 |>.erase n
theorem flagCount : flags.length = 21 := by decide +kernel
theorem casesNamed : C0.g = deletion 17 ∧ C1.g = deletion 20 ∧ C2.g = deletion 12 :=
  by decide +kernel

def independent (xs : List Nat) := xs.all (fun i => xs.all (fun j => !cross i j))
def support (cuffs : List Nat) (x : Nat) := cuffs.filter (cross x)

/-- The six cuffs and three quadrilaterals. Every pair of triangle edges
is contained in a quadrilateral, determining the three twist equations. -/
def layout (g c q : List Nat) : Bool :=
  let rem := g.filter fun i => !c.contains i && !q.contains i
  let triangles := rem.map (support c)
  let quads := q.map (support c)
  let common := fun (a b : List Nat) => a.filter (fun i => b.contains i)
  g.length == 19 && decide g.Nodup && c.length == 6 && q.length == 3 &&
    decide (c++q).Nodup && (c++q).all g.contains && independent c && independent q &&
    rem.length == 10 && triangles.eraseDups.length == 4 &&
    quads.eraseDups.length == 3 && quads.all (fun u => u.length == 4) &&
    triangles.all (fun t => t.length == 3 &&
      quads.all (fun u => (common t u).length == 2) &&
      (quads.map (common t)).eraseDups.length == 3)

theorem layouts :
    layout C0.g [12,20,35,47,55,59] [27,28,31] = true ∧
    layout C1.g [14,17,31,33,47,62] [49,54,55] = true ∧
    layout C2.g [14,17,31,33,47,62] [49,54,55] = true := by decide +kernel

theorem twists (i j k : Int) (a : i+j=0) (b : j+k=0) (c : k+i=0) :
    i=0 ∧ j=0 ∧ k=0 := by omega

def listed (xs : List Nat) : Prop :=
  xs ∈ leaves0 ∨ xs ∈ leaves1 ∨ xs ∈ leaves2 ∨ xs ∈ leaves7 ∨
    xs ∈ leaves8 ∨ xs ∈ leaves9

def NoSeven (xs : List Nat) : Prop :=
  ∀ t : List Nat, (∀ i ∈ t, i ∈ xs) → independent7 t ≠ true

def Choice (xs g : List Nat) : Prop :=
  iso xs g = true ∧ (∃ c q, layout g c q = true) ∧
  ∀ A B, Signed g A → Signed g B → Vanishes g A → Vanishes g B →
    ∃ (v : Nat → Int) (z : Int), (∀ i, v i = 1 ∨ v i = -1) ∧ (z = 1 ∨ z = -1) ∧
      ∀ i ∈ g, ∀ j ∈ g, A i j = z * v i * v j * B i j

def Result (xs : List Nat) : Prop :=
  Choice xs (deletion 17) ∨ Choice xs (deletion 20) ∨ Choice xs (deletion 12)

theorem classify {xs : List Nat} {M : Matrix}
    (input : listed xs) (ind : NoSeven xs) (a : Signed xs M) (v : AllEight xs M) :
    Result xs := by
  unfold Result
  rw [← casesNamed.1,← casesNamed.2.1,← casesNamed.2.2]
  rcases input with h|h|h|h|h|h
  · exact Or.inl ⟨List.all_eq_true.mp leaves0_ok xs h,⟨_,_,layouts.1⟩,
      fun _ _ => Signed.unique C0.rigid⟩
  · exact Or.inr (Or.inl ⟨List.all_eq_true.mp leaves1_ok xs h,⟨_,_,layouts.2.1⟩,
      fun _ _ => Signed.unique C1.rigid⟩)
  · exact Or.inr (Or.inr ⟨List.all_eq_true.mp leaves2_ok xs h,⟨_,_,layouts.2.2⟩,
      fun _ _ => Signed.unique C2.rigid⟩)
  · have e : iso xs C7.g = true := List.all_eq_true.mp leaves7_ok xs h
    obtain ⟨N,b,d⟩ := transport e (by simp [C7.g]) a v
    exact (C7.excluded _ (b.toRank d)).elim
  · have e : iso xs C8.g = true := List.all_eq_true.mp leaves8_ok xs h
    obtain ⟨N,b,d⟩ := transport e (by simp [C8.g]) a v
    exact (C8.excluded _ (b.toRank d)).elim
  · exact (ind (xs.take 7) (fun _ hi => List.mem_of_mem_take hi)
      (List.all_eq_true.mp leaves9_ok xs h)).elim

#print axioms classify
#print axioms twists

/-- All orderings of the stored leaves are allowed. The missing step in the
exhaustive search is precisely the implication to Covered. -/
def Covered (g : List Nat) := ∃ xs, xs.Perm g ∧ listed xs

def Classified (g : List Nat) := ∃ xs, xs.Perm g ∧ Result xs

theorem classifyGraph {g : List Nat} {M : Matrix}
    (cover : Covered g) (ind : NoSeven g) (a : Signed g M) (v : AllEight g M) :
    Classified g := by
  obtain ⟨xs,perm,h⟩ := cover
  have mem : ∀ i ∈ xs, i ∈ g := fun _ hi => perm.mem_iff.mp hi
  have nod : NoSeven xs := fun t sub => ind t (fun i hi => mem i (sub i hi))
  have m : Signed xs M := ⟨fun i hi => a.labels i (mem i hi),
    fun i hi j hj => a.skew i (mem i hi) j (mem j hj),
    fun i hi j hj => a.support i (mem i hi) j (mem j hj)⟩
  exact ⟨xs,perm,classify h nod m (fun t ht sub => v t ht (fun i hi => mem i (sub i hi)))⟩

#print axioms classifyGraph
end Klein.Pf
