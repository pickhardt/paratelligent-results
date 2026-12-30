import TwentyAxesBase
import EighteenModesMirror

/-! # Transported component axes on the six charts

A channel is a finite block of coefficients together with the signed angular
residue. The order below is checked against the radial expansion itself.
For a letter word acting on a column of channel values, the scalar coefficient
for the k-th channel is obtained by acting on the k-th coordinate vector. -/
namespace Bolza.Quasi.Mirrors
open Radial
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

structure ChannelOrder (t : Family) (d : ℕ) where
  code : Fin d → Channel
  inj : Function.Injective code
  rows : List.ofFn code = t.entries

def orderT : ChannelOrder .T 3 where
  code := ![(none,T1),(some 2,T1),(none,T3)]
  inj := by intro i j; fin_cases i <;> fin_cases j <;> decide
  rows := by rfl

def orderU : ChannelOrder .U 4 where
  code := ![(none,U01),(some 1,U01),(none,U23),(some 3,U23)]
  inj := by intro i j; fin_cases i <;> fin_cases j <;> decide
  rows := by rfl

def orderE : ChannelOrder .E 2 where
  code := ![(none,E1),(none,E2)]
  inj := by intro i j; fin_cases i <;> fin_cases j <;> decide
  rows := by rfl

namespace ChannelOrder
variable {d : ℕ} {t : Family} (o : ChannelOrder t d) (M : Mat d)

def base (z : ℂ) (k : Fin d) : ℝ :=
  Radial.channel (expansion t.idx) (o.code k).1 (o.code k).2 z

def defect (z : ℂ) (k : Fin d) : ℝ :=
  Radial.channel (residual t.idx) (o.code k).1 (o.code k).2 z

theorem field (z : ℂ) : List.ofFn (o.base z) = t.field z := by
  rw [Family.field,← o.rows,List.map_ofFn]
  rfl

open Classical in
def row (w : Word) (i : Fin d) (q : Channel) : ℝ :=
  if h : ∃ k, o.code k = q then transform M w (Pi.single h.choose (1:ℝ)) i else 0

theorem row_code (w : Word) (i k : Fin d) :
    o.row M w i (o.code k) = transform M w (Pi.single k (1:ℝ)) i := by
  have h : ∃ u, o.code u = o.code k := ⟨k,rfl⟩
  rw [row,dif_pos h,o.inj h.choose_spec]

def axes (h : Orth M) (i : Fin d) (j : Fin 6) : Lens.Axes where
  c := o.row M (Flag.head j) i
  bound q := by
    unfold row
    split
    · exact transform_entry h _ _ _
    · norm_num

theorem apply_axes (h : Orth M) (l : LinearAction M) (i : Fin d) (j : Fin 6)
    (f : Channel → ℝ) :
    (t.entries.map fun q => (o.axes M h i j).c q * f q).sum =
      transform M (Flag.head j) (fun k => f (o.code k)) i := by
  rw [← o.rows,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,axes,row_code]
  exact transform_expand l _ (fun k => f (o.code k)) _

theorem raw (h : Orth M) (l : LinearAction M) (i : Fin d) (j : Fin 6) (z : ℂ) :
    (o.axes M h i j).raw t z = transform M (Flag.head j) (o.base z) i :=
  o.apply_axes M h l i j (fun q => Radial.channel (expansion t.idx) q.1 q.2 z)

theorem res (h : Orth M) (l : LinearAction M) (i : Fin d) (j : Fin 6) (z : ℂ) :
    (o.axes M h i j).res t z = transform M (Flag.head j) (o.defect z) i :=
  o.apply_axes M h l i j (fun q => Radial.channel (residual t.idx) q.1 q.2 z)
end ChannelOrder

def axesT (i : Fin 3) (j : Fin 6) : Lens.Axes := orderT.axes T orthT i j
def bareT (z : ℂ) : Fin 3 → ℝ := orderT.base z

theorem bareT_field (z : ℂ) : List.ofFn (bareT z) = Family.field .T z :=
  orderT.field z

theorem axesT_raw (i : Fin 3) (j : Fin 6) (z : ℂ) :
    (axesT i j).raw .T z = transform T (Flag.head j) (bareT z) i :=
  orderT.raw T orthT linearT i j z

theorem axesT_res (i : Fin 3) (j : Fin 6) (z : ℂ) :
    (axesT i j).res .T z = transform T (Flag.head j) (orderT.defect z) i :=
  orderT.res T orthT linearT i j z

def axesU (i : Fin 4) (j : Fin 6) : Lens.Axes := orderU.axes U orthU i j
def bareU (z : ℂ) : Fin 4 → ℝ := orderU.base z

theorem bareU_field (z : ℂ) : List.ofFn (bareU z) = Family.field .U z :=
  orderU.field z

theorem axesU_raw (i : Fin 4) (j : Fin 6) (z : ℂ) :
    (axesU i j).raw .U z = transform U (Flag.head j) (bareU z) i :=
  orderU.raw U orthU linearU i j z

theorem axesU_res (i : Fin 4) (j : Fin 6) (z : ℂ) :
    (axesU i j).res .U z = transform U (Flag.head j) (orderU.defect z) i :=
  orderU.res U orthU linearU i j z

def axesE (i : Fin 2) (j : Fin 6) : Lens.Axes := orderE.axes E orthE i j
def bareE (z : ℂ) : Fin 2 → ℝ := orderE.base z

theorem bareE_field (z : ℂ) : List.ofFn (bareE z) = Family.field .E z :=
  orderE.field z

theorem axesE_raw (i : Fin 2) (j : Fin 6) (z : ℂ) :
    (axesE i j).raw .E z = transform E (Flag.head j) (bareE z) i :=
  orderE.raw E orthE linearE i j z

theorem axesE_res (i : Fin 2) (j : Fin 6) (z : ℂ) :
    (axesE i j).res .E z = transform E (Flag.head j) (orderE.defect z) i :=
  orderE.res E orthE linearE i j z

#print axioms axesT_raw
#print axioms axesU_raw
#print axioms axesE_raw
#print axioms axesT_res
#print axioms axesU_res
#print axioms axesE_res
end
end Bolza.Quasi.Mirrors
