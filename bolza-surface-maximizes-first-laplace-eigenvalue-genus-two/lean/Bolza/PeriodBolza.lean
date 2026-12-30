import PeriodMarked
import PeriodArcReference

/-! Period localization with the four concrete cycles. To use the
result, identify the two holomorphic forms of a marked quintic with
their periods. Only membership in the Hodge plane is required.
The forms, scale, cycles and integration map are fixed definitions. -/
namespace Bolza.PC.Fixed
open PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

def column (a : Parameters) (j : Fin 2) : Cohom :=
  readout.symm fun i => ∫ t in Set.Ioc (0:ℝ) 1, deriv (circles i).x t *
    ((circles i).x t ^ j.val) / (circles i).moving a 1 t

def Holomorphic (a : Parameters) (L : Plane) := ∀ j, column a j ∈ L

def terminal (r : SecondKind form) {a : Parameters} {L : Plane}
    (h : Holomorphic a L) : Terminal (baseReference r) a L where
  form := column a
  hol := h
  integral := fun j i => congrFun (readout.apply_symm_apply (fun v =>
    ∫ t in Set.Ioc (0:ℝ) 1, deriv (circles v).x t *
      ((circles v).x t ^ j.val) / (circles v).moving a 1 t)) i

variable {H U V W B X : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge.Surface H U V W}

structure Geometry (d : PeriodHodge.Surface H U V W) (B X : Type) where
  engine : Engine d
  deformation : d.Deformation B X
  pairing : Riemann deformation.atlas
  torelli : ClassicalTorelli deformation.atlas.cohom
  bilinear : SecondKind form

namespace Geometry
variable (g : Geometry d B X)

def setting : Setting d B X :=
  ⟨g.engine,g.deformation,g.pairing,g.torelli,baseReference g.bilinear⟩

theorem atZero (x : X) (h : g.setting.represents x 0) : x = g.setting.base :=
  g.setting.atZero x h

variable [CompleteSpace U]

theorem localize (s : B) (a : Parameters)
    (hol : Holomorphic a (g.deformation.atlas.periods s)) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      g.deformation.atlas.periods (g.deformation.deform h) = g.deformation.atlas.periods s ∧
      g.deformation.atlas.forget (g.deformation.deform h) = g.deformation.atlas.forget s ∧
      ∀ k : H, ‖k‖ ≤ 0.033 →
        g.deformation.atlas.periods (g.deformation.deform k) = g.deformation.atlas.periods s →
        k = h :=
  g.setting.marked s (terminal g.bilinear hol)

/-- The smaller coefficient box has already been established when this
argument is used. No choice of a uniform family of markings is required. -/
def Chart (x : X) (q : Box) : Prop :=
  ∃ (s : B) (a : Parameters), g.deformation.atlas.forget s = x ∧
    ‖a.b‖ ≤ q.b ∧ ‖a.c‖ ≤ q.c ∧ ‖a.e‖ ≤ q.e ∧
    Holomorphic a (g.deformation.atlas.periods s)

def data {x : X} {q : Box} (c : g.Chart x q) : PeriodData (g.setting.represents x) := by
  let s := Classical.choose c
  let a := Classical.choose (Classical.choose_spec c)
  have t := Classical.choose_spec (Classical.choose_spec c)
  have eq : g.deformation.atlas.forget s = x := t.1
  exact eq ▸ g.setting.data s (terminal g.bilinear (a := a) t.2.2.2.2)

def periodInput {q : X → Box} {gap : X → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 → g.Chart x (q x)) :
    ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      PeriodData (g.setting.represents x) :=
  fun x hx b => g.data (chart x hx b)

#print axioms atZero
#print axioms localize
#print axioms periodInput
end Geometry
end
end Bolza.PC.Fixed
