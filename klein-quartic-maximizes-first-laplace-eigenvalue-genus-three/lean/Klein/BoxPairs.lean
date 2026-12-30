import BoxChart

/-! Verified witnesses for the 66 choices of omitted triangles. Each witness
is a permutation of the four vertices and a second label in the representative
list. Triangle equality checks both the edge set and the distinguished edge. -/
namespace Klein.Box.Tetra
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

def ends : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def mapsEdge (p : List ℕ) (a b : ℕ) : Bool :=
  let s := ends[a]?.getD (4,4)
  let t := ends[b]?.getD (4,4)
  let u := p[s.1]?.getD 4
  let v := p[s.2]?.getD 4
  (u == t.1 && v == t.2) || (v == t.1 && u == t.2)

def mapsTriangle (p : List ℕ) (a b : ℕ) : Bool :=
  mapsEdge p (edge a (a%3)) (edge b (b%3)) &&
  (List.range 3).all (fun i => (List.range 3).any (fun j => mapsEdge p (edge a i) (edge b j)))

def validPair (i j : ℕ) (w : List ℕ × ℕ) : Bool :=
  let p := w.1
  let m := w.2
  p.length == 4 && (List.range 4).all (fun k => p.contains k) &&
  [1,3,4,5,6,7,8].contains m &&
  ((mapsTriangle p 0 i && mapsTriangle p m j) || (mapsTriangle p 0 j && mapsTriangle p m i))

def witnesses : List (List ℕ × ℕ) :=
  [([2,1,0,3],1),
   ([2,0,1,3],1),
   ([1,2,0,3],1),
   ([1,0,3,2],3),
   ([1,2,0,3],6),
   ([1,0,3,2],4),
   ([1,3,0,2],6),
   ([1,3,0,2],8),
   ([1,3,0,2],7),
   ([3,1,0,2],1),
   ([1,0,2,3],4),
   ([1,2,0,3],7),
   ([0,3,1,2],8),
   ([3,0,1,2],1),
   ([1,3,0,2],1),
   ([2,0,3,1],4),
   ([2,1,0,3],6),
   ([2,0,3,1],3),
   ([0,2,3,1],8),
   ([3,1,0,2],7),
   ([3,0,1,2],4),
   ([2,3,0,1],7),
   ([2,3,0,1],8),
   ([2,3,0,1],6),
   ([3,2,0,1],7),
   ([3,2,0,1],8),
   ([3,2,0,1],6),
   ([3,2,0,1],1),
   ([0,3,2,1],8),
   ([2,1,0,3],7),
   ([2,0,1,3],4),
   ([3,0,2,1],4),
   ([3,1,0,2],6),
   ([3,0,2,1],3),
   ([3,0,2,1],1),
   ([2,3,0,1],1),
   ([2,1,3,0],4),
   ([2,1,3,0],3),
   ([2,1,3,0],5),
   ([1,2,3,0],8),
   ([3,1,0,2],4),
   ([3,0,1,2],7),
   ([2,1,3,0],8),
   ([3,2,0,1],4),
   ([3,0,2,1],7),
   ([2,3,1,0],7),
   ([2,3,1,0],6),
   ([2,3,1,0],8),
   ([3,2,1,0],7),
   ([3,2,1,0],6),
   ([3,2,1,0],8),
   ([3,2,1,0],4),
   ([3,2,1,0],3),
   ([3,2,1,0],5),
   ([3,2,1,0],1),
   ([1,3,2,0],8),
   ([2,1,0,3],4),
   ([2,0,1,3],7),
   ([3,1,2,0],4),
   ([3,1,2,0],3),
   ([3,1,2,0],5),
   ([3,1,2,0],7),
   ([3,2,0,1],5),
   ([3,1,2,0],8),
   ([3,1,2,0],1),
   ([2,3,1,0],1)]

def witness (i j : ℕ) := witnesses[j*(j-1)/2+i]?.getD ([],0)

theorem all_pairs : (List.range 12).all (fun j =>
    (List.range j).all (fun i => validPair i j (witness i j))) = true := by
  decide +kernel

theorem pair {i j : ℕ} (h : i < j) (k : j < 12) :
    validPair i j (witness i j) = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp all_pairs j (List.mem_range.mpr k))
    i (List.mem_range.mpr h)

#print axioms pair
end Klein.Box.Tetra
