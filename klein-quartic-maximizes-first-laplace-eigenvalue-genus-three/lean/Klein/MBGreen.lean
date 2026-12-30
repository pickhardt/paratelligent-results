import MBFrame

/-! # The reference Green identity for arbitrary scalar tests

Use a global lift of a scalar times a constant vector. Polarize
both norm identities before taking components. The first-mode
restriction and the boundary cancellation are common to every
deformation. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {e : Evaluation μ c} {g : ℝ} {T : Tests S}

namespace SmoothSections
variable (d : SmoothSections T e g)

def embed (v : V) (h : S → ℝ) : H := by
  classical
  exact if k : h ∈ T.smooth then (d.lift v h k).choose else 0

theorem embed_spec {v : V} {h : S → ℝ} (u : h ∈ T.smooth) :
    c.global (d.embed v h) ∧ d.smooth (d.embed v h) ∧
      ∀ x, e.val (d.embed v h) x = h x • v := by
  rw [embed,dif_pos u]
  exact (d.lift v h u).choose_spec

theorem weak (z : H) (b : c.global z) (v : V) (h : S → ℝ) (u : h ∈ T.smooth) :
    (∫ x, ⟪e.grad z v x,T.grad h x⟫_ℝ ∂μ) = ⟪c.lap z,c.u (d.embed v h)⟫_ℝ := by
  obtain ⟨a,t,r⟩ := d.embed_spec (v:=v) u
  rw [← Evaluation.global_energy z _ b a]
  exact (e.energy_pair v _ _ (fun x => (d.lift_gradient t u r x).1)
    (fun x => (d.lift_gradient t u r x).2)).symm

variable {t eig : ℝ}
def green (a : CoFrame μ t eig) (s : Operators c g)
    (smooth : ∀ h, a.smooth h ↔ h ∈ T.smooth)
    (der : a.grad = T.grad) : e.Green a s where
  regular := d.smooth
  elliptic := d.elliptic
  continuous z r := ⟨d.measured r false,d.measured r true⟩
  smooth z hz v := (smooth _).mpr (d.component _ hz (Tests.functional v))
  derivative z hz v := der ▸ d.projection v hz
  test v h := c.u (d.embed v h)
  pair z v h k := e.volume_pair v z _ (d.embed_spec ((smooth h).mp k)).2.2
  parts z _ b v h k := by
    rw [der]
    exact d.weak _ b v h ((smooth h).mp k)

#print axioms weak
#print axioms green
end SmoothSections
end
end Klein.Stability.ComplexTest
