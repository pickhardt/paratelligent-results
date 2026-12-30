import QDRead
import QDGlue

/-! Points with a unique lift and the projective coordinates of a disk germ. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Filter Topology
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

theorem SamePoint.refl (p : Triple) : SamePoint p p := ⟨1,one_ne_zero,(one_smul _ _).symm⟩

theorem SamePoint.symm {p q : Triple} (h : SamePoint p q) : SamePoint q p := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,(inv_smul_smul₀ ha _).symm⟩

theorem SamePoint.trans {p q r : Triple} (h : SamePoint p q) (g : SamePoint q r) :
    SamePoint p r := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨b,hb,hq⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,by rw [hp,hq,smul_smul]⟩

def Ordinary (b : Disks d) (x : S) := ∀ y, SamePoint (b.p y) (b.p x) → y = x

def InteriorDense (b : Disks d) := ∀ x, ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧
  ∀ n, Ordinary b (d.pt x (s n))

namespace Disks
variable (b : Disks d)

theorem interior (h : InteriorDense b) : ∃ x : S, ∀ y, SamePoint (b.p y) (b.p x) → y=x := by
  obtain ⟨x,_,_,_⟩ := b.onto ![1,0,0] (fun e => one_ne_zero (congrFun e 0 : (1:ℂ) = 0))
    (by simp [klein])
  obtain ⟨s,_,hs⟩ := h x
  exact ⟨_,hs 0⟩

theorem center_lift (x : S) : SamePoint (b.forms.v x) (b.p x) :=
  ⟨_, (b.frame x).nonzero, rfl⟩

theorem germ_center (x : S) :
    ∀ᶠ t in 𝓝 (0:ℂ), SamePoint (b.germ x t) (b.forms.v (d.pt x (direct (d.orientation x) t))) := by
  filter_upwards [isOpen_ball.mem_nhds origin] with t ht
  let e := d.orientation x
  let z := direct e t
  have hz : ‖z‖ < 1 := by
    cases h : d.orientation x <;> simpa [mem_ball,z,e,h,direct_value] using ht
  have eq : b.forms.v (d.pt x z) = direct e (b.forms.scale x z) • b.germ x t := by
    funext i
    change b.forms.v (d.pt x z) i = direct e (b.forms.scale x z) *
      direct e (b.forms.localForm x i z)
    rw [← direct_mul,← b.forms.change x z hz i]
    cases h : d.orientation x <;> simp [e,h,direct_value]
  apply SamePoint.symm
  refine ⟨_,?_,eq⟩
  intro zero
  rw [zero,zero_smul] at eq
  exact (b.frame _).basepoint eq

#print axioms germ_center
end Disks
end
end Klein.Stability.Tiles.Triangulation
