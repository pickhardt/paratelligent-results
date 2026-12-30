import NineteenMultiplicity
import NineteenJetPower
import MomentBase

/-! # Signed frame changes for the first gradient triple

A measure-preserving map on the surface need not be presented by a
globally smooth trivialization. The chart germs give the chain rule
pointwise. Green's identity then identifies gradients of smooth scalar
representatives that agree almost everywhere.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Lens Mirrors Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}
    {a : Frame μ}

structure MirrorGerm (p : X → ℂ → X) (a : Frame μ) where
  A : Fin 3 → X → ℂ ≃ₗᵢ[ℝ] ℂ
  germ : ∀ i x, (fun z => a.g i (Tube.scaled p x z)) =ᶠ[𝓝 0]
    fun z => Tube.scaled p (a.g i x) (A i x z)
  orient : ∀ i x v, A i x v = A i x 1 * (if i = 1 then v else star v)

namespace MirrorGerm
variable (b : MirrorGerm p a)

include b in
theorem iso : Isometric p a := fun i x => ⟨b.A i x, b.germ i x⟩

def phase (i : Fin 3) (x : X) : ℂ := star (b.A i x 1)

theorem unit (i : Fin 3) (x : X) : ‖b.phase i x‖ = 1 := by
  rw [phase,norm_star,(b.A i x).norm_map,norm_one]

theorem chain (i : Fin 3) (x : X) (f : X → ℝ) (h : C2 p f) :
    grad p f (a.g i x) = b.A i x (grad p (f ∘ a.g i) x) := by
  let L := (b.A i x).toContinuousLinearEquiv.toContinuousLinearMap
  have t : HasFDerivAt (chart p f (a.g i x)) (innerSL ℝ (grad p f (a.g i x))) (L 0) := by
    rw [map_zero]
    exact (h.cOne (a.g i x)).2
  have e : chart p (f ∘ a.g i) x =ᶠ[𝓝 0] (chart p f (a.g i x) ∘ L) := by
    filter_upwards [b.germ i x] with z hz
    exact congrArg f hz
  have u := (t.comp 0 L.hasFDerivAt).congr_of_eventuallyEq e
  have v := ((orthogonal_pull _ (b.iso i) f h).1.cOne x).2
  have w := u.unique v
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := (b.A i x).surjective y
  rw [(b.A i x).inner_map_map]
  exact congrArg (fun M : ℂ →L[ℝ] ℝ => M z) w

theorem pull_star (i : Fin 3) (x : X) (f : X → ℝ) (h : C2 p f) :
    star (grad p f (a.g i x)) = b.phase i x *
      (if i = 1 then star (grad p (f ∘ a.g i) x) else grad p (f ∘ a.g i) x) := by
  rw [b.chain i x f h,b.orient,star_mul',phase]
  split <;> simp

end MirrorGerm

variable [TopologicalSpace X]

theorem Calculus.gradient_ae (c : Calculus μ p) {f g : X → ℝ} (u : C2 p f)
    (v : C2 p g) (e : f =ᵐ[μ] g) : grad p f =ᵐ[μ] grad p g := by
  let d := fun x => f x - g x
  have k : C2 p d := fun x => (u x).sub (v x)
  obtain ⟨_,int,eq⟩ := c.green d k d (grad p d) k.cOne
  have zero : ∫ x, ⟪grad p d x,grad p d x⟫_ℝ ∂μ = 0 := by
    rw [← eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [e] with x ex
    change (f x - g x) * lap p d x = 0
    rw [ex,sub_self,zero_mul]
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => real_inner_self_nonneg) int).mp zero
  filter_upwards [z] with x hx
  have sub : grad p d x = grad p f x - grad p g x :=
    congrArg Jet.g ((AtJet.ofSmooth (u x)).minus (AtJet.ofSmooth (v x))).2
  change ⟪grad p d x,grad p d x⟫_ℝ = 0 at hx
  rw [real_inner_self_eq_norm_sq,sub] at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

#print axioms MirrorGerm.pull_star
#print axioms Calculus.gradient_ae
end
end Bolza.Quasi.Surface
