import Std
namespace Klein.Box.Tetra
def cycles : List (List Nat) :=
  [[0,3,1],[0,4,2],[1,5,2],[3,5,4],[0,3,5,2],[0,4,5,1],[1,3,4,2]]

def third : List (List Nat) :=
  [[0,2,1,4,3,0],[2,0,0,5,0,3],[1,0,0,0,5,4],
   [4,5,0,0,0,1],[3,0,5,0,0,2],[0,3,4,1,2,0]]

def count (i : Nat) := if i<12 then 3 else 4

def which (i : Nat) := if i<12 then i/3 else i-8

def edge (i j : Nat) := ((cycles[which i]?.getD [])[j%count i]?.getD 0)

def other (p q : Nat) := ((third[p]?.getD [])[q]?.getD 0)

def cuff (p : Nat) : Fin 12 := ⟨p%6,by omega⟩

def twist (p : Nat) : Fin 12 := ⟨p%6+6,by omega⟩
def representatives : List Nat := [1,3,4,5,6,7,8]
end Klein.Box.Tetra
