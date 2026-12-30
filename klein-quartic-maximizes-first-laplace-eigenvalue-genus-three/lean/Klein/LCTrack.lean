import LCDarts

/-! # Lengths of the six arcs of a crossing triple

Allow coincident endpoints. One directed interval then has length
zero and the other covers a whole period. This keeps the collapsed
triangular disk in the computation. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts

structure Interval (t : ℝ) where
  r : ℝ
  s : ℝ
  start : r ∈ Set.Ico 0 t
  stop : s ∈ Set.Ico 0 t

namespace Interval
variable {t : ℝ} (u : Interval t)
def width (b : Bool) := if b then t-arc t u.r u.s else arc t u.r u.s

theorem valid (b : Bool) : 0 ≤ u.width b ∧ u.width b ≤ t := by
  obtain ⟨h,k⟩ := u.start
  obtain ⟨p,q⟩ := u.stop
  unfold width arc
  split_ifs <;> constructor <;> linarith
theorem total : u.width false + u.width true = t := by simp [width]
end Interval

structure Marks (a : Cycles l) (i j k : ℕ) : Prop where
  base : a.surface.meet i j = 1
  side : a.surface.meet k i = 1
  apex : a.surface.meet k j = 1

variable {a : Cycles l} {i j k : ℕ} (m : Marks a i j k)
namespace Marks

def I : Interval (l i) :=
  ⟨_,_,(a.center m.side).2.2.1,(a.center m.base).2.1⟩
def J : Interval (l j) :=
  ⟨_,_,(a.center m.base).2.2.1,(a.center m.apex).2.2.1⟩
def K : Interval (l k) :=
  ⟨_,_,(a.center m.apex).2.1,(a.center m.side).2.1⟩

def width (z : Arc) :=
  if z.1=0 then m.I.width z.2 else if z.1=1 then m.J.width z.2 else m.K.width z.2

theorem triWidth (q : Code) (d : Bool) :
    ∃ r s t, (0 ≤ r ∧ r ≤ l i ∧ 0 ≤ s ∧ s ≤ l j ∧ 0 ≤ t ∧ t ≤ l k) ∧
      ((A q d false).map m.width).sum = r+s+t ∧
      ((A q d true).map m.width).sum = (l i-r)+(l j-s)+(l k-t) := by
  let x := next q d (0,false)
  let y := next q d x
  refine ⟨_,_,_,⟨(m.I.valid false).1,(m.I.valid false).2,(m.J.valid x.2).1,(m.J.valid x.2).2,
    m.K.valid y.2⟩,?_⟩
  have p : ((A q d false).map m.width).sum =
      m.I.width false + m.J.width x.2 + m.K.width y.2 := by
    change m.I.width false + (m.J.width x.2 + (m.K.width y.2 + 0)) = _
    rw [add_zero,add_assoc]
  refine ⟨p,?_⟩
  have h := split q d m.width
  change _ = (m.I.width false + m.I.width true) + (m.J.width false + m.J.width true) +
    (m.K.width false + m.K.width true) at h
  rw [m.I.total,m.J.total,m.K.total,p] at h
  linarith only [h]

theorem hexWidth (q : Code) (d : Bool) : ((H q d).map m.width).sum = l i+l j+l k := by
  rw [around]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) m.I.total m.J.total) m.K.total

#print axioms triWidth
end Marks
end Darts

end Lifted
end
end Klein.Primitive
