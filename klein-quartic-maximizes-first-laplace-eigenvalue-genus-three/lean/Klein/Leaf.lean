import Pfaffian
namespace Klein.Pf
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def adj (xs : List Nat) := xs.map (fun i => xs.map (cross i))
def iso (a b : List Nat) : Bool :=
  a.length == b.length && decide a.Nodup && decide b.Nodup && adj a == adj b
def independent7 (xs : List Nat) : Bool :=
  xs.length == 7 && decide xs.Nodup && xs.all (fun i => xs.all fun j => !cross i j)
def validList (c : List Nat) (xs : List Nat) : Bool :=
  if c.isEmpty then independent7 (xs.take 7) else iso xs c
def Checked (c : List Nat) (L : List (List Nat)) := L.all (validList c)
theorem join {c : List Nat} {a b : List (List Nat)} (h : Checked c a = true) (k : Checked c b = true) : Checked c (a ++ b) = true := by
  unfold Checked at *
  simp only [List.all_append,h,k,Bool.and_self]
end Klein.Pf
