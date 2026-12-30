import CMChains
import CMTiles
import Mathlib.Data.Real.Archimedean

/-! The marked surface is constructed by crossing doubled seams and
gluing cuffs. Signed arclengths add to the twist modulo circumference. -/
namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

abbrev Raw := Fin 4 × Bool × Hull

def bank (p : Port) (b : Bool) (a t : ℝ) : Raw := (p.1,b,rim p.2 a t)
def matchAt (a u : ℝ) (b c : Bool) (s t : ℝ) : Prop :=
  s ∈ Icc 0 a ∧ t ∈ Icc 0 a ∧ ∃ n : ℤ, signed b s + signed c t = u + n * (2*a)

inductive Leg (w u : Width) : Raw → Raw → ℝ → Prop
  | inside (v b x y) : Leg w u (v,b,x) (v,b,y) (chordCost (corners w v) x y)
  | seam (v b j t) :
      Leg w u (v,b,seamPoint j t) (v,!b,seamPoint j t) 0
  | stitch (i b c s t) (h : matchAt (w i) (u i) b c s t) :
      Leg w u (bank (origin i) b (w i) s) (bank (target i) c (w i) t) 0

theorem match_exists {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∃ t, matchAt a u true true t t := by
  let v := u / (2*a)
  have e : Int.fract v * (2*a) = u - (⌊v⌋ : ℝ) * (2*a) := by
    rw [Int.fract,sub_mul,show v * (2*a) = u from div_mul_cancel₀ _ (by positivity)]
  have b : Int.fract v * a ∈ Icc 0 a :=
    ⟨mul_nonneg (Int.fract_nonneg _) ha.le,
      mul_le_of_le_one_left ha.le (Int.fract_lt_one v).le⟩
  refine ⟨_,b,b,-⌊v⌋,?_⟩
  simp only [signed,if_true,Int.cast_neg]
  linarith only [e]

variable {w u : Width}
def Reach (w u : Width) (x y : Raw) := ∃ r, Chain (Leg w u) x y r

theorem Reach.trans {x y z : Raw} (h : Reach w u x y) (k : Reach w u y z) :
    Reach w u x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,.join a b⟩

theorem Reach.symm {x y : Raw} (h : Reach w u x y) : Reach w u y x := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,.back a⟩

theorem across (v : Fin 4) (b : Bool) (x y : Hull) : Reach w u (v,b,x) (v,true,y) := by
  cases b
  · let z := seamPoint 0 0
    exact ⟨_,.join (.one (.inside v false x z))
      (.join (.one (.seam v false 0 0)) (.one (.inside v true z y)))⟩
  · exact ⟨_,.one (.inside ..)⟩

theorem travel (hw : ∀ i, 0 < w i) (x y : Raw) (lt : x.1 < y.1) : Reach w u x y := by
  obtain ⟨v,b,s⟩ := x
  obtain ⟨z,c,t⟩ := y
  obtain ⟨i,rfl,rfl⟩ := full v z lt
  obtain ⟨r,h⟩ := match_exists (hw i) (u i)
  have bridge : Reach w u (bank (origin i) true (w i) r) (bank (target i) true (w i) r) :=
    ⟨0,.one (.stitch _ _ _ _ _ h)⟩
  exact (across _ b s _).trans (bridge.trans (across _ c t _).symm)

theorem linked (hw : ∀ i, 0 < w i) (x y : Raw) : Reach w u x y := by
  rcases lt_trichotomy x.1 y.1 with lt|eq|gt
  · exact travel hw x y lt
  · obtain ⟨v,b,s⟩ := x
    obtain ⟨z,c,t⟩ := y
    change v = z at eq
    subst z
    exact (across _ b s t).trans (across _ c t t).symm
  exact (travel hw y x gt).symm

def net (p : Marking) : Net Raw where
  leg := Leg (width p) (shift p)
  nonneg := by
    intro x y r h
    cases h with
    | inside => exact cost_ge _ _ _
    | seam | stitch => exact le_rfl
  connected := linked (width_pos p)

abbrev Glued (p : Marking) := (net p).Space

def place (p : Marking) (v : Fin 4) (b : Bool) (x : Hull) : Glued p := (net p).point (v,b,x)

theorem seams (p : Marking) (v b j t) :
    place p v b (seamPoint j t) = place p v (!b) (seamPoint j t) :=
  (net p).identify (.seam ..)

theorem cuffs (p : Marking) (i b c s t) (h : matchAt (width p i) (shift p i) b c s t) :
    (net p).point (bank (origin i) b (width p i) s) =
    (net p).point (bank (target i) c (width p i) t) :=
  (net p).identify (.stitch _ _ _ _ _ h)

#print axioms linked
#print axioms cuffs
end
end Klein.Hexagonal
