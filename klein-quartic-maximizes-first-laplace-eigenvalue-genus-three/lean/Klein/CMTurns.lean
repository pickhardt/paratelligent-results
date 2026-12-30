import CMGlue
import HDDeck
import LGFlip

/-! Integer shifts change the congruence witness. Reflection exchanges sheets. -/
namespace Klein.Hexagonal
open Pants Pants.Weave Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 25000

def flip (x : Raw) : Raw := (x.1,!x.2.1,x.2.2)
theorem twice (x : Raw) : flip (flip x) = x := by simp [flip]
def exchange : Raw ≃ Raw := ⟨flip,flip,twice,twice⟩

variable {w u v : Width} {x y : Raw} {r : ℝ}
theorem flip_leg (a : Leg w u x y r) : Leg w (-u) (flip x) (flip y) r := by
  cases a with
  | inside => exact .inside ..
  | seam => exact .seam ..
  | stitch i b c s t h =>
    obtain ⟨hs,ht,n,e⟩ := h
    refine .stitch i (!b) (!c) s t ⟨hs,ht,-n,?_⟩
    rw [signed_flip,signed_flip,Int.cast_neg,Pi.neg_apply]
    linarith only [e]

theorem shift_leg (h : ∀ i, ∃ k : ℤ, v i = u i + k*(2*w i))
    (a : Leg w u x y r) : Leg w v x y r := by
  cases a with
  | inside => exact .inside ..
  | seam => exact .seam ..
  | stitch i b c s t q =>
    obtain ⟨hs,ht,n,e⟩ := q
    obtain ⟨k,f⟩ := h i
    refine .stitch i b c s t ⟨hs,ht,n-k,?_⟩
    rw [Int.cast_sub,e,f]
    ring

variable {p q : Marking}

def reflect (a : width q = width p) (b : shift q = -shift p) : Glued p ≃ᵢ Glued q := by
  apply Net.transport exchange
  intro x y r
  change Leg (width p) (shift p) x y r ↔ Leg (width q) (shift q) (flip x) (flip y) r
  rw [a,b]
  refine ⟨flip_leg,fun h => ?_⟩
  simpa only [twice,neg_neg] using flip_leg h

def retwist (a : width q = width p)
    (b : ∀ i, ∃ k : ℤ, shift q i = shift p i + k*(2*width p i)) : Glued p ≃ᵢ Glued q := by
  apply Net.transport (Equiv.refl _)
  intro x y r
  change Leg (width p) (shift p) x y r ↔ Leg (width q) (shift q) x y r
  rw [a]
  refine ⟨shift_leg b,shift_leg ?_⟩
  intro i
  obtain ⟨k,h⟩ := b i
  refine ⟨-k,?_⟩
  rw [h,Int.cast_neg]
  ring

def mirror (a : q.val = Reverse.coords p.val) : Glued p ≃ᵢ Glued q := by
  apply reflect
  · funext i
    rw [width,a,Reverse.len]
    rfl
  · funext i
    rw [shift,a,Reverse.turn]
    rfl

def turn (k : ℕ) (a : q.val = unitTurn p.val k) : Glued p ≃ᵢ Glued q := by
  apply retwist
  · funext i
    have n : cuff i.val ≠ twist k := by
      intro e
      have := congrArg Fin.val e
      simp only [cuff,twist] at this
      omega
    rw [width,a,unitTurn,if_neg n]
    rfl
  · intro i
    unfold shift width
    rw [a,unitTurn]
    split
    next h =>
      have e : cuff i.val = cuff k := by
        apply Fin.ext
        have := congrArg Fin.val h
        simp only [twist] at this
        change i.val % 6 = k % 6
        omega
      exact ⟨1,by simp [e]⟩
    next => exact ⟨0,by simp⟩

#print axioms mirror
#print axioms turn
end
end Klein.Hexagonal
