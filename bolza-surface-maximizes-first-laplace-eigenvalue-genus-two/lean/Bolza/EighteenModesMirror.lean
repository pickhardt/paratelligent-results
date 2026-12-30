import EighteenModesGram
import MirrorMathVector

/-! # Feeding the finite mirror checks into the spectral calculation

Each neighbor is described by its position in the mirror lens, the
frame changes, and the component axes. The discrepancy and derivative
are calculated from the polynomial mirror error. A missing neighbor
has cutoff identically zero. The normalization of the partition of
unity and its two product rules are applied to these quantities. -/
namespace Bolza.Quasi.Lens
open Radial Bolza.Mirror MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def D (t : Family) := (valueUnits t : ℝ)/10^12
def G (t : Family) := (slopeUnits t : ℝ)/10^12

def gradient (L : ℂ →L[ℝ] ℝ) : ℂ := ⟨L 1,L Complex.I⟩

private theorem gradient_self (L : ℂ →L[ℝ] ℝ) :
    L (gradient L) = ‖gradient L‖^2 := by
  let z := gradient L
  have e : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  change L z = ‖z‖^2
  conv_lhs => rw [← e]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Complex.sq_norm,Complex.normSq_apply]
  rfl

def transition (x : Transition ℝ) (t : Family) : ℂ → ℝ :=
  vector (offset t) t.entries.length x.axes

def derivative (x : Transition ℝ) (t : Family) : ℂ →L[ℝ] ℝ :=
  (fderiv ℝ (transition x t) x.point).comp
    (((1-‖x.point‖^2)/2 : ℝ) • x.turn.toContinuousLinearMap)

theorem gradient_cost (x : Transition ℝ) (t : Family) :
    ‖gradient (derivative x t)‖ ≤ |G t| := by
  have bound (v : ℂ) : ‖derivative x t v‖ ≤ ‖v‖ * |G t| := by
    by_cases h : DifferentiableAt ℝ (transition x t) x.point
    · have i : HasDerivAt
          (fun s : ℝ => x.point + (s:ℂ) * velocity x.point (x.turn v))
          (velocity x.point (x.turn v)) 0 := by
        simpa only [Complex.real_smul,one_smul] using
          (((hasDerivAt_id' (0:ℝ)).smul_const (velocity x.point (x.turn v))).const_add x.point)
      have d : HasDerivAt (fun s : ℝ => transition x t
          (x.point + (s:ℂ)*velocity x.point (x.turn v)))
          (fderiv ℝ (transition x t) x.point (velocity x.point (x.turn v))) 0 :=
        h.hasFDerivAt.comp_hasDerivAt_of_eq 0 i (by simp)
      have k : x.g t v = derivative x t v := by
        change deriv (fun s : ℝ => transition x t
          (x.point + (s:ℂ)*velocity x.point (x.turn v))) 0 = _
        rw [d.deriv]
        simp only [derivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
          LinearIsometry.coe_toContinuousLinearMap,Complex.real_smul,velocity]
      rw [← k]
      exact (x.costs t).2 v
    · rw [derivative,fderiv_zero_of_not_differentiableAt h,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,norm_zero]
      positivity
  have k := bound (gradient (derivative x t))
  rw [gradient_self,Real.norm_of_nonneg (sq_nonneg _)] at k
  by_cases e : gradient (derivative x t) = 0
  · rw [e,norm_zero]; exact abs_nonneg _
  · exact le_of_mul_le_mul_left (by rw [← sq]; exact k) (norm_pos_iff.mpr e)

def first (z : ℂ) (R : ℂ →ₗᵢ[ℝ] ℂ) : ℂ :=
  (d1 (param z)/0.06) • R ((1-‖z‖^2) • z)

def second (z : ℂ) : ℝ :=
  -d2 (param z)*‖(1-‖z‖^2) • z‖^2/0.06^2 - d1 (param z)*(1-‖z‖^2)^2/0.06

theorem derivatives {z : ℂ} (hz : ‖z‖^2 ≤ 0.23) (R : ℂ →ₗᵢ[ℝ] ℂ) :
    ‖first z R‖ ≤ rawG z ∧ |second z| ≤ rawL z := by
  have a : 0 ≤ 1-‖z‖^2 := by linarith
  have b : 1-‖z‖^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have d : ‖(1-‖z‖^2) • z‖ ≤ 0.48 := by
    rw [norm_smul,Real.norm_of_nonneg a]
    exact (mul_le_of_le_one_left (norm_nonneg z) b).trans
      (by nlinarith only [hz,norm_nonneg z])
  constructor
  · rw [first,norm_smul,R.norm_map,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.06)]
    have h := mul_le_mul_of_nonneg_left d (abs_nonneg (d1 (param z)))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 0.06)
  · unfold second
    apply (abs_sub _ _).trans
    simp only [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖(1-‖z‖^2) • z‖),
      abs_of_nonneg (sq_nonneg (1-‖z‖^2)),abs_of_nonneg (sq_nonneg (0.06:ℝ)),
      abs_of_pos (by norm_num : (0:ℝ)<0.06)]
    unfold rawL
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) d 2) (abs_nonneg _)) (by positivity))
      (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ a b)) (by norm_num))

/-- A reflection in the common mirror. The sign convention for the
axes is chosen so that the discrepancy is neighbor minus center. -/
structure Neighbor where
  x : Transition ℝ
  radial : ℂ →ₗᵢ[ℝ] ℂ

def Neighbor.side (n : Neighbor) (t : Family) : Side (D t) (G t) where
  z := mobius (-star n.x.point)
  near := n.x.there
  diff := n.x.d t
  grad := gradient (derivative n.x t)
  V := first (mobius (-star n.x.point)) n.radial
  lap := second (mobius (-star n.x.point))
  value := by rw [← Real.norm_eq_abs]; exact (n.x.costs t).1
  slope := gradient_cost _ _
  cutoff := (derivatives n.x.there n.radial).1
  second := (derivatives n.x.there n.radial).2

def edge : ℂ := (Real.sqrt 0.23 : ℝ)

theorem edge_sq : ‖edge‖^2 = 0.23 := by
  rw [edge,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

theorem boundary : weight edge = 0 := by
  norm_num [weight,param,edge_sq,quintic]

def absent (t : Family) : Side (D t) (G t) where
  z := edge
  near := edge_sq.le
  diff := 0
  grad := 0
  V := 0
  lap := 0
  value := by rw [abs_zero]; exact abs_nonneg _
  slope := by rw [norm_zero]; exact abs_nonneg _
  cutoff := by rw [norm_zero]; unfold rawG; positivity
  second := by rw [abs_zero]; unfold rawL; positivity

def side (t : Family) (o : Option Neighbor) : Side (D t) (G t) :=
  match o with
  | some n => n.side t
  | none => absent t

/-- A row of an orthogonal change of basis has entries of norm at most one. -/
structure Axes where
  c : Radial.Channel → ℝ
  bound : ∀ j, |c j| ≤ 1

def Axes.raw (e : Axes) (t : Family) (z : ℂ) : ℝ :=
  (t.entries.map fun j => e.c j * Radial.channel (expansion t.idx) j.1 j.2 z).sum

def Axes.res (e : Axes) (t : Family) (z : ℂ) : ℝ :=
  (t.entries.map fun j => e.c j * Radial.channel (residual t.idx) j.1 j.2 z).sum

theorem Axes.bound_res (e : Axes) (t : Family) (z : ℂ) :
    |e.res t z| ≤ t.error z := by
  unfold Axes.res Family.error envelope
  generalize t.entries = L
  induction L with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (e.bound j)) ih

#print axioms gradient_cost
#print axioms Neighbor.side
#print axioms Axes.bound_res
end
end Bolza.Quasi.Lens

namespace Bolza.Quasi.Lens
open Radial Bolza.Mirror MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips

structure Local where
  p : ℂ
  near : ‖p‖^2 ≤ 0.17
  q : Option Neighbor
  r : Option Neighbor
  e₀ : Axes
  e₁ : Axes
  e₂ : Axes

namespace Local
variable (l : Local) (t : Family)

def a := side t l.q
def b := side t l.r
def den := 1 + (weight (l.a t).z + weight (l.b t).z)

theorem pos : 0 < l.den t := by
  have u := (raw _ (l.a t).near).1
  have v := (raw _ (l.b t).near).1
  unfold den
  positivity

def diff := (l.den t)⁻¹ * (weight (l.a t).z * (l.a t).diff + weight (l.b t).z * (l.b t).diff)
def grad := (l.den t)⁻¹ • ((weight (l.a t).z • (l.a t).grad + weight (l.b t).z • (l.b t).grad) +
  (((l.a t).diff-l.diff t) • (l.a t).V + ((l.b t).diff-l.diff t) • (l.b t).V))
def defect := (l.den t)⁻¹ *
  ((l.e₀.res t l.p + weight (l.a t).z * l.e₁.res t (l.a t).z +
    weight (l.b t).z * l.e₂.res t (l.b t).z) +
   ((l.a t).term (l.diff t) (l.grad t) + (l.b t).term (l.diff t) (l.grad t)))

def patch : Patch t (D t) (G t) (l.diff t) (l.defect t) where
  p := l.p
  center := l.near
  a := l.a t
  b := l.b t
  v := l.grad t
  r₁ := l.e₀.res t l.p
  r₂ := l.e₁.res t (l.a t).z
  r₃ := l.e₂.res t (l.b t).z
  local₁ := l.e₀.bound_res _ _
  local₂ := l.e₁.bound_res _ _
  local₃ := l.e₂.bound_res _ _
  glued := mul_inv_cancel_left₀ (l.pos t).ne' _
  gradient := by
    change l.den t • l.grad t = _
    rw [grad,smul_smul,mul_inv_cancel₀ (l.pos t).ne',one_smul]
  product := mul_inv_cancel_left₀ (l.pos t).ne' _

end Local

structure Fields (m : Model) (lam : ℕ → ℝ) (t : Family) (d : ℕ) where
  p : Fin d → Lp ℝ 2 m.μ
  f : Fin d → m.H
  R : Fin d → m.H
  weak : ∀ i k, ⟪m.basis.fn k,R i⟫_ℝ =
    (lam k - eigen t.idx)*⟪m.basis.fn k,f i⟫_ℝ
  localData : ∀ i, ∀ᵐ z ∂m.μ, ∃ l : Local,
    p i z = l.e₀.raw t l.p ∧ m.j (f i) z = l.e₀.raw t l.p + l.diff t ∧
    m.j (R i) z = l.defect t

variable {m : Model} {lam : ℕ → ℝ} {t : Family} {d : ℕ}

def Fields.field (s : Fields m lam t d) {c δ ε : ℝ}
    (hc : eigen t.idx = c) (hd : D t = δ) (he : G t = ε) : Quasi.Field m lam t d c δ ε where
  p := s.p
  f := s.f
  R := s.R
  weak := hc ▸ s.weak
  chart := by
    intro i
    filter_upwards [s.localData i] with z h
    obtain ⟨l,x,y,w⟩ := h
    rw [x,y,w,add_sub_cancel_left,← hd,← he]
    exact ⟨l.patch t⟩

structure Input (lam : ℕ → ℝ) where
  model : Model
  T : Fields model lam .T 3
  U : Fields model lam .U 4
  E : Fields model lam .E 2
  aT : TAction T.p
  aU : UAction U.p
  aE : EAction E.p
  normT : (∑ i, ‖T.p i‖^2) = Cub.I 0
  normU : (∑ i, ‖U.p i‖^2) = Cub.I 2
  normE : (∑ i, ‖E.p i‖^2) = Cub.I 3

def Input.symmetry (s : Input lam) : Symmetry lam where
  t := ⟨s.model,
    s.T.field (by norm_num [eigen,Family.idx,lT,scaleL,center])
      (by norm_num [D,valueUnits]) (by norm_num [G,slopeUnits]),
    s.U.field (by norm_num [eigen,Family.idx,lU,scaleL])
      (by norm_num [D,valueUnits]) (by norm_num [G,slopeUnits]),
    s.E.field (by norm_num [eigen,Family.idx,lE,scaleL])
      (by norm_num [D,valueUnits]) (by norm_num [G,slopeUnits])⟩
  T := s.aT
  U := s.aU
  E := s.aE
  normT := s.normT
  normU := s.normU
  normE := s.normE

theorem Input.bands (s : Input lam) : Bands lam :=
  s.symmetry.bands Cub.I0.1 Cub.I2.1 Cub.I3.1

theorem Input.enclosure {gap : ℝ} (s : Input lam) (budget : Budget lam)
    (first : lam 0 = gap) (minimal : ∀ i, gap ≤ lam i) :
    3.838886 ≤ gap ∧ gap ≤ 3.838889 := s.bands.enclosure budget first minimal

#print axioms Local.patch
#print axioms Input.bands
#print axioms Input.enclosure
end
end Bolza.Quasi.Lens
