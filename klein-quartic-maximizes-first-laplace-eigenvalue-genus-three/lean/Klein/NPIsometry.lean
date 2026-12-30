import JMImage
import NPSpectral
import LBSection
/-! The global Laplacian is natural under isometries. The tiling
gives the change of area and the action on the broken trial section. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

def rho (k : Symmetry.G) := U (ComplexColumn.item k) (ComplexColumn.member k)

/-- Left action on the chamber labels, including reflection. -/
structure Slides where
  rel : Symmetry.G → Equiv.Perm Face
  exactAction : ∀ k i v, carrier ((rel k).symm i) v = rho k (carrier i v)

variable (σ : Slides)
def move (k : Symmetry.G) := a.chamber.action ((σ.rel k).symm)
abbrev projected := a.spectrum.operators.Y a.f

theorem iso (k : Symmetry.G) : MeasurePreserving (a.move σ k) μ μ :=
  a.chamber.iso _

/-- Transport the graph of the Laplacian. This applies to all global
sections and only to the ordinary, unprojected action. -/
def Natural : Prop := ∀ k (z : H), a.domain.calculus.global z →
  ∃ w, a.domain.calculus.global w ∧
    (∀ x, a.eval.val w (a.move σ k x) = rho k (a.eval.val z x)) ∧
    (∀ᵐ x ∂μ, a.repr (a.domain.lap w) (a.move σ k x) = rho k (a.repr (a.domain.lap z) x))

theorem transport (k : Symmetry.G) :
    ∀ᵐ x ∂μ, a.eval.val a.f (a.move σ k x) = rho k (a.eval.val a.f x) := by
  filter_upwards [a.value,(a.iso σ k).quasiMeasurePreserving.ae a.value] with x hx hy
  rw [hx,hy]
  unfold move Chamber.UAt Chamber.pointAt
  rw [a.chamber.action_at]
  exact σ.exactAction k (a.chamber.cut x).1 _

theorem lift_eigen (h : a.Natural σ) (k : Symmetry.G) {z : H} (hz : a.domain.calculus.global z)
    (e : a.domain.lap z = g • a.domain.u z) :
    ∃ w, a.domain.calculus.global w ∧ a.domain.lap w = g • a.domain.u w ∧
      ∀ x, a.eval.val w (a.move σ k x) = rho k (a.eval.val z x) := by
  obtain ⟨w,hw,q,r⟩ := h k z hz
  refine ⟨w,hw,?_,q⟩
  let v := a.domain.lap w - g • a.domain.u w
  have p : ∀ᵐ x ∂μ, ‖a.repr v (a.move σ k x)‖^2 = (0:ℝ) := by
    filter_upwards [r,a.inclusion z,(a.iso σ k).quasiMeasurePreserving.ae (a.inclusion w)] with x hx j l
    simp only [v,map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,hx,e,j,l,q,
      ← Complex.coe_smul,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  have w₀ := (a.isometry v).2
  rw [← (a.iso σ k).integral_comp' (fun x => ‖a.repr v x‖^2),integral_congr_ae p, integral_zero] at w₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp w₀.symm))

theorem equivariant (h : a.Natural σ) (k : Symmetry.G) (x : S) :
    a.eval.val a.projected (a.move σ k x) = rho k (a.eval.val a.projected x) := by
  have y := a.spectrum.operators.first (a.domain.u a.f)
  obtain ⟨w,hw,e,q⟩ := a.lift_eigen σ h k (z:=a.projected) y.1 y.2
  have t : ‖a.domain.calculus.u (a.f-w)‖^2 = ‖a.domain.calculus.u (a.f-a.projected)‖^2 := by
    rw [← (a.eval.volume _).2,← (a.eval.volume _).2,← (a.iso σ k).integral_comp' (fun x =>
      ‖a.eval.val (a.f-w) x‖^2)]
    apply integral_congr_ae
    filter_upwards [a.transport σ k] with t qt
    simp only [map_sub,Pi.sub_apply,qt,q]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [a.spectrum.unique a.f w hw e t] at q
  exact q x
#print axioms equivariant
end Tiles.Triangulation
end
end Klein.Stability
