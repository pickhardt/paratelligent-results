import MCRibbon

/-! # Sheet increments and integral homology
Choose one lift of each point as origin for its fibre. The relative
labels along a directed side multiply in order. Their abelianizations
give the existing boundary chains after reduction modulo two. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

structure Sheets (a : Cycles l) where
  G : Type
  [grp : Group G]
  hom : G →* Multiplicative Coordinates
  f : ℕ → ℝ → G
  mon : ℕ → G
  periodic : ∀ i r, f i (r + l i) = mon i * f i r
  read : ∀ i, (hom (mon i)).toAdd = a.v i

attribute [local instance] Sheets.grp
namespace Sheets
variable (d : Sheets a)

def cls (g : d.G) := (d.hom g).toAdd

theorem join (x y : d.G) : d.cls (x*y) = d.cls x + d.cls y := by
  simp [cls]

theorem back (x : d.G) : d.cls (x⁻¹) = -d.cls x := by
  simp [cls]

theorem trivial : d.cls 1 = 0 := by simp [cls]

def periods : PrimitiveClass a where
  f n r := d.cls (d.f n r)
  period n r := by rw [d.periodic,d.join,add_comm]; exact congrArg _ (d.read n)

variable (m : Marks a i j k)

def step (x : Arc) : d.G :=
  let n := Marks.carrier (i:=i) (j:=j) (k:=k) x.1
  (d.f n (m.interval x.1).r)⁻¹ * d.f n (m.atTime x (m.width x))

def word (w : List Arc) := (w.map (d.step m)).prod

theorem side (x : Arc) (t : Fin 6) :
    (d.cls (d.step m x)) t % 2 = (d.periods.edge m x) t % 2 := by
  rw [step]
  simp only [join,back,PrimitiveClass.edge,PrimitiveClass.delta,Marks.atTime,advance,periods]
  split <;> simp <;> omega

theorem chain (w : List Arc) (t : Fin 6) :
    d.cls (d.word m w) t % 2 = (w.map (d.periods.edge m)).sum t % 2 := by
  induction w with
  | nil => simp [word,trivial]
  | cons x w ih =>
    rw [show d.word m (x::w) = d.step m x * d.word m w by simp [word],join,
      List.map_cons,List.sum_cons,Pi.add_apply,Pi.add_apply]
    have h := d.side m x t
    omega

theorem core {w : List Arc} {b : ℕ} (z : d.G)
    (h : d.word m w = z * d.mon b * z⁻¹ ∨ d.word m w = z * (d.mon b)⁻¹ * z⁻¹)
    (t : Fin 6) : a.v b t % 2 = (w.map (d.periods.edge m)).sum t % 2 := by
  have e : d.cls (d.mon b) = a.v b := d.read b
  rw [← d.chain m w t]
  rcases h with h|h <;> rw [h] <;> simp only [join,back,e,Pi.neg_apply,Pi.add_apply] <;> omega

#print axioms chain
#print axioms core
end Sheets
end
end Klein.Primitive.Lifted.Darts
