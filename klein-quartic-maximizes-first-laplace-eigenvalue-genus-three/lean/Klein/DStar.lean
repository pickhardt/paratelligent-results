import DWrap
import DPort

/-! The two half-collars of a fixed marked point share one oriented
axis. The opposite port reverses both longitudinal and transverse
coordinates. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

open UnitVector

def collarTurn (e : Bool) : UnitVector ≃ᵢ UnitVector :=
  if e then IsometryEquiv.refl _ else
    flipX.trans ((exchangeAxes.trans flipX).trans exchangeAxes)

theorem turn_base (e : Bool) : collarTurn e base = base := by
  cases e
  · apply equal_xy <;> simp [collarTurn,flipX,exchangeAxes,reflectAxis,base,swap]
  · rfl

theorem turn_y (e : Bool) (q : UnitVector) : (collarTurn e q).y = signed e q.y := by
  cases e <;> rfl

theorem turn_axis (e : Bool) (t : ℝ) : collarTurn e (east t base) = east (signed e t) base := by
  cases e
  · apply equal_xy <;> simp [collarTurn,flipX,exchangeAxes,reflectAxis,east,base,swap,signed]
  · rfl

theorem turn_dist (e : Bool) (q : UnitVector) : dist (collarTurn e q) base = dist q base :=
  calc
    _ = dist (collarTurn e q) (collarTurn e base) := by rw [turn_base]
    _ = _ := (collarTurn e).dist_eq q base

theorem axis_inj {s t : ℝ} (h : east s base = east t base) : s = t := by
  apply Real.sinh_injective
  simpa [east,base] using congrArg UnitVector.x h

theorem axis_dist (t : ℝ) : dist (east t base) base = |t| := by
  rw [plane_dist,← plane_time]
  simpa [east,base] using inverse_cosh (abs_nonneg t)

structure CuffStar (p : Marking) (i : Fin 6) where
  s : Bool → ℝ
  sign : Bool → Bool
  glued : matchAt (width p i) (shift p i) (sign true) (sign false) (s true) (s false)

namespace CuffStar
variable {p : Marking} {i : Fin 6} (C : CuffStar p i)

theorem joins (e : Bool) :
    matchAt (width p i) (shift p i) (C.sign e) (C.sign (!e)) (C.s e) (C.s (!e)) := by
  cases e
  · exact match_swap.mp C.glued
  · exact C.glued

theorem slot (e : Bool) :
    C.s e ∈ Icc 0 (width p (edgeAt (terminal i e).1 (terminal i e).2)) := by
  rw [terminal_edge]
  exact (C.joins e).1

def branch (i : Fin 6) (v : Fin 4) := decide (v = (origin i).1)

theorem branch_eq (i : Fin 6) (e : Bool) : branch i (terminal i e).1 = e := by
  have h : ∀ k f, branch k (terminal k f).1 = f := by decide
  exact h i e

def ok (e c : Bool) := allows (width p i) (C.s e) (C.sign e) c
def live (w : Sheet) := ∃ e, w.1 = (terminal i e).1 ∧ C.ok e w.2

def raw (i : Fin 6) (e c : Bool) (x : Hull) : Raw := ((terminal i e).1,c,x)
def atPort (e c : Bool) (x : Hull) :=
  localFrame p (terminal i e) (C.s e) c (develop (corners (width p) (terminal i e).1) x)
def coord (e c : Bool) (x : Hull) := collarTurn e (C.atPort e c x)
def dev (x : Raw) := C.coord (branch i x.1) x.2.1 x.2.2

theorem dev_raw (e c : Bool) (x : Hull) : C.dev (raw i e c x) = C.coord e c x := by
  simp only [dev,raw,branch_eq]

theorem coord_rim (e c : Bool) (t : ℝ) (ht : t ∈ Icc 0 (width p i)) :
    C.coord e c (rim (terminal i e).2 (width p i) t) =
      east (signed e (signed c (t-C.s e))) base := by
  have h := local_rim p (terminal i e) (C.s e) c t
  rw [terminal_edge] at h
  unfold coord atPort
  rw [h ht,turn_axis]

theorem live_cases {x : Raw} (h : C.live (sheet x)) :
    ∃ e c t, x = raw i e c t ∧ C.ok e c := by
  obtain ⟨e,k,a⟩ := h
  exact ⟨e,x.2.1,x.2.2,Prod.ext k rfl,a⟩

theorem dev_bank (e c : Bool) (t : ℝ) (ht : t ∈ Icc 0 (width p i)) :
    C.dev (bank (terminal i e) c (width p i) t) =
      east (signed e (signed c (t-C.s e))) base :=
  (C.dev_raw e c _).trans (C.coord_rim e c t ht)

def anchor := bank (origin i) (C.sign true) (width p i) (C.s true)

theorem anchor_dev : C.dev C.anchor = base := by
  have k := C.dev_bank true (C.sign true) _ C.glued.1
  rw [sub_self] at k
  exact k.trans (by simp [signed,zero_axis])

theorem anchor_live : C.live (sheet C.anchor) := ⟨true,rfl,Or.inl rfl⟩

#print axioms dev_bank
end CuffStar
end
end Klein.Hexagonal
