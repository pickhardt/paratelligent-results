import MarkHomology
import MarkPants
import Mathlib.Data.List.Nodup
namespace Klein.Mark
open Pf
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

/-- Match the reference list g to the ordered leaf xs by position. -/
def indexMap (xs g : L) (i : Nat) := xs.getD (g.idxOf i) 0

def reindex (A : Matrix) (f : Nat → Nat) : Matrix := fun i j => A (f i) (f j)

def reorient (A : Matrix) (v : Nat → Int) (z : Int) : Matrix :=
  fun i j => z * v i * v j * A i j

theorem positioned {xs g : L} (e : iso xs g = true) :
    g.map (indexMap xs g) = xs ∧
    ∀ i ∈ g, ∀ j ∈ g, cross (indexMap xs g i) (indexMap xs g j) = cross i j := by
  simp only [iso,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨len,_⟩,nd⟩,u⟩ := e
  have m : g.map (indexMap xs g) = xs := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    rw [List.getElem_map]
    simp [indexMap,List.idxOf_getElem nd,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  refine ⟨m,?_⟩
  unfold adj at u
  rw [← m] at u
  simp only [List.map_map,List.map_inj_left,Function.comp_apply] at u
  exact u

theorem pullSigned {xs g : L} {A : Matrix} (e : iso xs g = true)
    (bounds : ∀ i ∈ g, i < 64) (a : Signed xs A) (h : AllEight xs A) :
    Signed g (reindex A (indexMap xs g)) ∧ Vanishes g (reindex A (indexMap xs g)) := by
  obtain ⟨m,u⟩ := positioned e
  have sub (i) (hi : i ∈ g) : indexMap xs g i ∈ xs :=
    by simpa only [m] using (List.mem_map_of_mem (f := indexMap xs g) hi)
  refine ⟨⟨bounds,?_,?_⟩,?_⟩
  · exact fun i hi j hj => a.skew _ (sub _ hi) _ (sub _ hj)
  · intro i hi j hj
    rw [← u i hi j hj]
    exact a.support _ (sub _ hi) _ (sub _ hj)
  · intro t ht _ hs
    unfold reindex
    rw [← pf_map]
    apply h _ (by simp [ht])
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact sub i (hs i hi)

/-- The candidate matrix A is still on the original labels. The
reference matrix B need only be a signed realization with zero order-eight
Pfaffians. For the displayed matching, orientation choices precede the
annular comparison and work uniformly for every set of relative windings. -/
structure RigidOn (xs g c q : L) : Prop where
  choice : Choice xs g
  matching : g.map (indexMap xs g) = xs
  layoutOk : layout g c q = true
  pants : ForcedPants g c q
  align : ∀ A B : Matrix, Signed xs A → Signed g B → AllEight xs A → Vanishes g B →
    ∃ (v : Nat → Int) (z : Int), (∀ i, Sign (v i)) ∧ Sign z ∧
      EqualOn g (reorient (reindex A (indexMap xs g)) v z) B ∧
      ∀ (d : Nat → Int) (n : Matrix) (H : Type) [AddCommGroup H]
        (I : H →+ H →+ ℤ) (y : Nat → H),
        Homology g c q (reorient (reindex A (indexMap xs g)) v z) B d n I y → Common g c q n

theorem align {xs g c q : L} {ts : List L} {ids : Nat → Nat → L}
    (h : Choice xs g) (lay : layout g c q = true) (ok : valid g c q = true)
    (cert : check g c q ts ids = true) (bounds : ∀ i ∈ g, i < 64)
    (dis : independent c = true) : RigidOn xs g c q := by
  refine ⟨h,(positioned h.1).1,lay,forced ok,?_⟩
  intro A B a b x y
  obtain ⟨a',x'⟩ := pullSigned h.1 bounds a x
  obtain ⟨v,z,hv,hz,e⟩ := h.2.2 B _ b a' y x'
  have e' : EqualOn g (reorient (reindex A (indexMap xs g)) v z) B :=
    fun i hi j hj => (e i hi j hj).symm
  have paths' := paths b y cert
  exact ⟨v,z,hv,hz,e',fun _ _ _ _ _ _ r =>
    twistsUnique b paths' (r.relations b paths' dis) e'⟩

def Rigid (g : L) := ∃ xs : L, xs.Perm g ∧
  (RigidOn xs C0.g c0 q0 ∨ RigidOn xs C1.g c1 q1 ∨ RigidOn xs C2.g c2 q2)

theorem refineClassification {g : L} (h : Classified g) : Rigid g := by
  obtain ⟨xs,p,r⟩ := h
  refine ⟨xs,p,?_⟩
  unfold Result at r
  rw [← casesNamed.1,← casesNamed.2.1,← casesNamed.2.2] at r
  rcases r with a|a|a
  · exact Or.inl (align a layouts.1 valid0 check0 (by simp [C0.g]) (by decide +kernel))
  · exact Or.inr (Or.inl (align a layouts.2.1 valid1 check1 (by simp [C1.g]) (by decide +kernel)))
  · exact Or.inr (Or.inr (align a layouts.2.2 valid2 check2 (by simp [C2.g]) (by decide +kernel)))

#print axioms refineClassification
end Klein.Mark
