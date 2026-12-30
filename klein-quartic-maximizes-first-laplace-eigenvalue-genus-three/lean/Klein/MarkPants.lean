import MarkPaths
namespace Klein.Mark
open Pf
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- A pant contributes a triple of cuff labels, allowing both ends of a
loop to lie on one pant. Each closed route has even incidence with it. -/
def evenAt (g : L) (i j k : Nat) :=
  g.all fun t => !(xor (cross t i) (xor (cross t j) (cross t k)))

/-- The candidate vertices, with cuffs in the fixed reference order. -/
def stars (g c q : L) : List L :=
  ((remaining g c q).map fun t => c.filter (fun i => !(cross t i))).eraseDups

def canonical (c : L) (i j k : Nat) := c.filter [i,j,k].contains

def starTest (g c q : L) : Bool :=
  c.all fun i => c.all fun j => c.all fun k =>
    !(evenAt g i j k) || (decide [i,j,k].Nodup && (stars g c q).contains (canonical c i j k))

def twice (c : L) (ps : List L) : Bool :=
  c.all fun i => (ps.filter fun s => s.contains i).length == 2

def fourTest (c : L) (v : List L) : Bool :=
  v.all fun w => v.all fun x => v.all fun y => v.all fun z =>
    !(twice c [w,x,y,z]) || decide ([w,x,y,z].Perm v)

/-- Check the complete graph on the four pants. Every two distinct
vertices have one common cuff, and the three quadrilaterals give the
three different two-cuff passages at each vertex. -/
def tetra (v : List L) (q : L) : Bool :=
  v.length == 4 && decide v.Nodup && v.all fun s =>
    let arcs := q.map (support s)
    s.length == 3 && decide s.Nodup &&
    (v.all fun t => s == t || (s.filter t.contains).length == 1) &&
    arcs.length == 3 && decide arcs.Nodup && arcs.all fun a => a.length == 2

def valid (g c q : L) : Bool :=
  starTest g c q && fourTest c (stars g c q) && tetra (stars g c q) q

theorem valid0 : valid C0.g c0 q0 = true := by decide +kernel
theorem valid1 : valid C1.g c1 q1 = true := by decide +kernel
theorem valid2 : valid C2.g c2 q2 = true := by decide +kernel

/-- The four triples are unordered. Reduction to canonical order counts
only one occurrence of a cuff on a pant, so we prove loop exclusion from
even incidence before using that each cuff belongs to two pants. -/
def Possible (g c s : L) : Prop :=
  ∃ i ∈ c, ∃ j ∈ c, ∃ k ∈ c, evenAt g i j k = true ∧ canonical c i j k = s

structure ForcedPants (g c q : L) : Prop where
  noLoop : ∀ i ∈ c, ∀ j ∈ c, ∀ k ∈ c, evenAt g i j k = true → [i,j,k].Nodup
  unique : ∀ w x y z, Possible g c w → Possible g c x → Possible g c y → Possible g c z →
    twice c [w,x,y,z] = true → [w,x,y,z].Perm (stars g c q)
  complete : tetra (stars g c q) q = true

theorem forced {g c q : L} (v : valid g c q = true) : ForcedPants g c q := by
  simp only [valid,starTest,fourTest,Bool.and_eq_true,List.all_eq_true] at v
  obtain ⟨⟨e,f⟩,t⟩ := v
  have loc (i) (hi : i ∈ c) (j) (hj : j ∈ c) (k) (hk : k ∈ c) (h : evenAt g i j k = true) :
      [i,j,k].Nodup ∧ canonical c i j k ∈ stars g c q := by
    simpa [h] using e i hi j hj k hk
  have mem (s : L) (a : Possible g c s) : s ∈ stars g c q := by
    obtain ⟨i,hi,j,hj,k,hk,h,rfl⟩ := a
    exact (loc i hi j hj k hk h).2
  refine ⟨fun i hi j hj k hk h => (loc i hi j hj k hk h).1,?_,t⟩
  intro w x y z hw hx hy hz h
  simpa [h] using f w (mem w hw) x (mem x hx) y (mem y hy) z (mem z hz)
#print axioms forced
end Klein.Mark
