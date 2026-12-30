import RealSmooth
import RealFunctions
import RealAreaPoint

/-! Closed forms and periods from harmonic representatives.

The exact part of a closed form is described by a single potential.
Its two components are the derivatives of the potential and of its
conjugate, since the second coefficient is stored conjugated. The
holomorphic remainders are unique by orthogonality. Consequently the
period vector is intrinsic even though a potential need not be unique.

In the wedge pairing the two exact terms cancel by Stokes. Each mixed
term vanishes by orthogonality. Only the Riemann relations for ordinary
holomorphic forms are needed to compute the remaining terms. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PeriodHodge RealL2
open Complex (I)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

structure HarmonicData (μ : Measure Point) where
  del : functions →ₗ[ℂ] U μ
  hol : Submodule ℂ (U μ)
  riemannRoch : Module.finrank ℂ hol = 2
  period : hol →ₗ[ℂ] Ambient
  stokes : ∀ w v : functions,
    ⟪del (functions.conjugation v),del w⟫_ℂ = ⟪del (functions.conjugation w),del v⟫_ℂ
  orthogonal : ∀ y ∈ hol, ∀ w : functions, ⟪y,del w⟫_ℂ = 0
  dense : Dense {x : U μ | ∃ w : functions, ∃ y ∈ hol, x = del w + y}
  isotropic : ∀ y z : hol, cross (period y) (period z) = 0
  riemann : ∀ y z : hol, cross (period y) (bar (period z)) = -2 * I * ⟪z.val,y.val⟫_ℂ

namespace HarmonicData
variable {μ : Measure Point} (d : HarmonicData μ)

/-- Orthogonal uniqueness needs no choice of normalization of the potential. -/
theorem unique_part {w v : functions} {y z : d.hol}
    (e : d.del w + y.val = d.del v + z.val) : y = z := by
  have he : y.val - z.val = d.del (v-w) := by
    rw [map_sub]
    calc
      _ = d.del w + y.val - z.val - d.del w := by abel
      _ = _ := by rw [e]; abel
  have ho := d.orthogonal _ (d.hol.sub_mem y.property z.property) (v-w)
  rw [← he] at ho
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp ho))

def closed (a : U μ × U μ) : Prop :=
  ∃ w : functions, ∃ y z : d.hol, a.1 = d.del w + y.val ∧
    a.2 = d.del (functions.conjugation w) + z.val

def represents (a : U μ × U μ) (p : Ambient) : Prop :=
  ∃ w : functions, ∃ y z : d.hol, a.1 = d.del w + y.val ∧
    a.2 = d.del (functions.conjugation w) + z.val ∧ p = d.period y + bar (d.period z)

/-- On pairs admitting no such decomposition set the unused value to zero. -/
def read (a : U μ × U μ) : Ambient := by
  classical
  exact if h : ∃ p, d.represents a p then h.choose else 0

theorem read_parts (a : U μ × U μ) (w : functions) (y z : d.hol)
    (ha : a.1 = d.del w + y.val)
    (hb : a.2 = d.del (functions.conjugation w) + z.val) :
    d.read a = d.period y + bar (d.period z) := by
  have h : ∃ p, d.represents a p := ⟨_,w,y,z,ha,hb,rfl⟩
  rw [read,dif_pos h]
  obtain ⟨v,i,j,h₁,h₂,e⟩ := h.choose_spec
  rw [e,d.unique_part (h₁.symm.trans ha),d.unique_part (h₂.symm.trans hb)]

private theorem left_zero (y : d.hol) (w : functions) :
    ⟪y.val,d.del w⟫_ℂ = 0 :=
  d.orthogonal _ y.property w

private theorem right_zero (y : d.hol) (w : functions) :
    ⟪d.del w,y.val⟫_ℂ = 0 :=
  inner_eq_zero_symm.mp (d.left_zero y w)

theorem wedge_parts (w v : functions) (y z p r : d.hol) :
    wedge (d.del w + y.val,d.del (functions.conjugation w) + z.val)
      (d.del v + p.val,d.del (functions.conjugation v) + r.val) =
      ⟪r.val,y.val⟫_ℂ - ⟪z.val,p.val⟫_ℂ := by
  simp only [wedge,inner_add_left,inner_add_right,d.left_zero,d.right_zero,add_zero,zero_add]
  rw [d.stokes w v]
  abel

theorem cross_parts (y z p r : d.hol) :
    cross (d.period y + bar (d.period z)) (d.period p + bar (d.period r)) =
      -2 * I * (⟪r.val,y.val⟫_ℂ - ⟪z.val,p.val⟫_ℂ) := by
  simp only [map_add,LinearMap.add_apply,d.isotropic,cross_bar,map_zero,d.riemann]
  rw [cross_skew (bar (d.period z)) (d.period p),d.riemann]
  ring

theorem bilinear (a b : U μ × U μ) (ha : d.closed a) (hb : d.closed b) :
    cross (d.read a) (d.read b) = -2 * I * wedge a b := by
  obtain ⟨w,y,z,h₁,h₂⟩ := ha
  obtain ⟨v,p,r,k₁,k₂⟩ := hb
  rw [d.read_parts _ _ _ _ h₁ h₂,d.read_parts _ _ _ _ k₁ k₂,d.cross_parts,
    ← d.wedge_parts w v y z p r,← h₁,← h₂,← k₁,← k₂]

theorem conjugate (a : U μ × U μ) (ha : d.closed a) :
    d.closed a.swap ∧ d.read a.swap = bar (d.read a) := by
  obtain ⟨w,y,z,h₁,h₂⟩ := ha
  have h₃ : a.swap.2 = d.del (functions.conjugation (functions.conjugation w)) + y.val := by
    rw [functions.involutive]
    exact h₁
  refine ⟨⟨functions.conjugation w,z,y,h₂,h₃⟩,?_⟩
  rw [d.read_parts a.swap _ z y h₂ h₃,d.read_parts a _ y z h₁ h₂]
  funext j
  simp [bar,add_comm]

theorem exact_form (w : functions) :
    d.closed (d.del w,d.del (functions.conjugation w)) ∧
    d.read (d.del w,d.del (functions.conjugation w)) = 0 := by
  refine ⟨⟨w,0,0,by simp,by simp⟩,?_⟩
  rw [d.read_parts _ w 0 0 (by simp) (by simp),map_zero,zero_add]
  funext j
  simp [bar]

theorem hol_form (y : d.hol) : d.closed (y.val,0) ∧ d.read (y.val,0) = d.period y := by
  refine ⟨⟨0,y,0,by simp,by simp⟩,?_⟩
  rw [d.read_parts _ 0 y 0 (by simp) (by simp),map_zero]
  funext j
  simp [bar]

def calculus : Calculus μ ↥functions where
  closed := d.closed
  periods := d.read
  riemann := d.bilinear
  conjugate := d.conjugate
  del := d.del
  j := functions.conjugation
  involution := functions.involutive
  exactForm := d.exact_form
  hol := d.hol
  hol_closed y h := (d.hol_form ⟨y,h⟩).1
  riemannRoch := d.riemannRoch
  forms := {x | ∃ w : functions, ∃ y ∈ d.hol, x = d.del w + y}
  dense_forms := d.dense
  hodge _ h := h
  period_smul c u h := by
    let y : d.hol := ⟨u,h⟩
    exact (d.hol_form (c • y)).2.trans
      ((map_smul d.period c y).trans (congrArg (c • ·) (d.hol_form y).2.symm))

theorem periods_decomposition (a : U μ × U μ) (w : functions) (y z : d.hol)
    (ha : a.1 = d.del w + y.val)
    (hb : a.2 = d.del (functions.conjugation w) + z.val) :
    d.calculus.periods a = d.period y + bar (d.period z) :=
  d.read_parts a w y z ha hb

theorem periods_hol (y : d.hol) : d.calculus.periods (y.val,0) = d.period y :=
  (d.hol_form y).2

#print axioms unique_part
#print axioms bilinear
#print axioms calculus
#print axioms periods_decomposition
#print axioms periods_hol
end HarmonicData
end
end Bolza.Geo
