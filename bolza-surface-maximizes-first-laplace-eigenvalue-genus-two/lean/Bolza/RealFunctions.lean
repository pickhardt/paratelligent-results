import RealBasePoint
import RealFieldsBase

/-!
Smooth complex-valued functions on the compact base curve. Test on the
germs of all analytic parametrizations in each of the two charts. An
equation valid on a neighborhood suffices, so an analytic germ can be
represented by any extension of its two coordinate functions.
-/
namespace Bolza.Geo
open PeriodSym.Curve Quintic
open scoped ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000

structure CurveGerm where
  reciprocal : Bool
  t : ℂ
  x : ℂ → ℂ
  y : ℂ → ℂ
  analytic_x : AnalyticAt ℂ x t
  analytic_y : AnalyticAt ℂ y t
  equation : ∀ᶠ z in 𝓝 t, y z ^ 2 =
    if reciprocal then base.rev (x z) else base.f (x z)

def CurveGerm.point (g : CurveGerm) (z : ℂ) : Point :=
  basePoint (if g.reciprocal then base.inf (g.x z,g.y z) else base.aff (g.x z,g.y z))

def functions : Submodule ℂ (Point → ℂ) where
  carrier := {f | ∀ g : CurveGerm, ContDiffAt ℝ ∞ (fun z => f (g.point z)) g.t}
  zero_mem' _ := contDiffAt_const
  add_mem' hf hg p := (hf p).add (hg p)
  smul_mem' c _ hf p := (contDiffAt_const (c := c)).mul (hf p)

namespace functions
instance : CoeFun ↥functions (fun _ => Point → ℂ) := ⟨fun f => f.val⟩

theorem finite (f : functions) {x y : ℂ → ℂ} {t : ℂ}
    (hx : AnalyticAt ℂ x t) (hy : AnalyticAt ℂ y t)
    (e : ∀ᶠ z in 𝓝 t, y z^2 = base.f (x z)) :
    ContDiffAt ℝ ∞ (fun z => f (basePoint (base.aff (x z,y z)))) t :=
  f.property ⟨false,t,x,y,hx,hy,e⟩

theorem reciprocal (f : functions) {u v : ℂ → ℂ} {t : ℂ}
    (hu : AnalyticAt ℂ u t) (hv : AnalyticAt ℂ v t)
    (e : ∀ᶠ z in 𝓝 t, v z^2 = base.rev (u z)) :
    ContDiffAt ℝ ∞ (fun z => f (basePoint (base.inf (u z,v z)))) t :=
  f.property ⟨true,t,u,v,hu,hv,e⟩

def conjugation : functions →ₗ[ℝ] functions where
  toFun f := ⟨fun p => conj (f p), fun g =>
    Complex.conjCLE.contDiff.contDiffAt.comp g.t (f.property g)⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact map_add (starRingEnd ℂ) (f p) (g p)
  map_smul' c f := by
    apply Subtype.ext
    funext p
    change conj (c • f p) = c • conj (f p)
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.real_smul]

theorem conjugation_apply (f : functions) (p : Point) :
    conjugation f p = conj (f p) := rfl

theorem involutive : Function.Involutive conjugation := by
  intro f
  apply Subtype.ext
  funext p
  exact Complex.conj_conj (f p)

#print axioms finite
#print axioms reciprocal
#print axioms involutive
end functions
end
end Bolza.Geo
