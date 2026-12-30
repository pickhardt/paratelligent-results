import LCDistance

/-! # Recovering the topological and normal-cut laws -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

variable {lam : ℝ} {a : Cycles l} {W : Weak lam a.Point}

structure Division (a : Cycles l) (W : Weak lam a.Point) where
  complement : ∀ (rank : ℕ → ℕ) (c : L), (c.map rank).Nodup → a.embedded (c.map rank) →
    Nonempty (Complement a.v rank c)
  dual : ∀ (c : L), c.Nodup → c ≠ [] → a.embedded c → Dual a.v c
  cut : ∀ (c : L) (n : c.Nodup) (e : c ≠ []) (s : a.embedded c) (b : ℕ → Bool),
    (dual c n e s).valid b → Regions (l:=l) W c.length (c.map l).sum

namespace Division
variable (q : Division a W)
def top : Topology a.surface where
  escape := a.toFamily.escape
  loops i _ := a.toFamily.loops i
  bigons i _ j _ := a.bigons i j
  cut rank c n s d := (q.complement rank c n (a.embed s d)).map Complement.pieces

def sides (c : L) (n : c.Nodup) (ne : c ≠ []) (s : ∀ i ∈ c, a.surface.simple i)
    (d : ∀ i ∈ c, ∀ j ∈ c, a.surface.meet i j = 0) (u : Null a.v c) :
    Regions (l:=l) W c.length (c.map l).sum := by
  have e : a.embedded c := by simpa using a.embed (rank:=id) (c:=c) s d
  let f := q.dual c n ne e
  exact q.cut c n ne e f.color (f.two u)

def cuts : Cuts a.surface W where
  split i si z := by
    have t := q.sides [i] (by simp) (by simp) (by simpa using si) (by simp [Surface.diagonal])
      (by simpa [Null] using z)
    have e : Regions (l:=l) W 1 (l i) := by simpa using t
    exact ⟨⟨_,_,e.relation rfl,e.markings rfl false,e.markings rfl true⟩⟩
  polar c n e _ s d u := by
    let k := q.sides c n (by rintro rfl; simp at e) s d u
    exact ⟨k.polar true,k.polar false,k.separate⟩

#print axioms top
#print axioms cuts
end Division

end Lifted
end
end Klein.Primitive
