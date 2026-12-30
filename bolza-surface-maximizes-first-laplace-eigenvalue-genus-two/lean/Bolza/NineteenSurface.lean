import NineteenCalculus

/-! # A spectral resolution on the surface with its disk Laplacian -/
namespace Bolza.Quasi.Surface
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 12000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

structure Resolution (μ : Measure X) (p : X → ℂ → X) where
  calculus : Calculus μ p
  b : Spectrum (Lp ℝ 2 μ)
  constant : (b.fn 0 : X → ℝ) =ᵐ[μ] fun _ => (Real.sqrt (4*Real.pi))⁻¹
  lam : ℕ → ℝ
  ordered : Monotone lam
  φ : ℕ → X → ℝ
  version : ∀ i, (b.fn (i+1) : X → ℝ) =ᵐ[μ] φ i
  smooth : ∀ i, C2 p (φ i)
  eigen : ∀ i x, lap p (φ i) x = lam i * φ i x

namespace Resolution
variable {p : X → ℂ → X} {μ : Measure X} (s : Resolution μ p)

def integration (ν : Measure X) [IsFiniteMeasure ν] : Integration ν μ p s.b s.lam where
  constant := s.constant
  φ := s.φ
  dφ := fun i => grad p (s.φ i)
  version := s.version
  smooth i := (s.smooth i).cOne
  int i := (s.calculus.weak (ν := ν) (s.smooth i)).int
  square i := (s.calculus.weak (ν := ν) (s.smooth i)).square
  energy i := (s.calculus.weak (ν := ν) (s.smooth i)).energy
  green := by
    intro i f g w _ _ _
    obtain ⟨_,h,k⟩ := s.calculus.green _ (s.smooth i) f g w
    have flip : (fun x => ⟪grad p (s.φ i) x,g x⟫_ℝ) =
        (fun x => ⟪g x,grad p (s.φ i) x⟫_ℝ) := funext fun _ => real_inner_comm _ _
    rw [flip]
    refine ⟨h,?_⟩
    rw [← k,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [s.eigen]
    ring

theorem first {ν : Measure X} [IsFiniteMeasure ν]
    (area : μ = ENNReal.ofReal (4*Real.pi) • ν) :
    s.lam 0 = Tube.firstGap ν p :=
  (s.integration ν).first_of_ordered area s.ordered

def model [IsFiniteMeasure μ] (vol : μ.real Set.univ = 4*Real.pi) : Model where
  X := X
  μ := μ
  area := vol
  H := Lp ℝ 2 μ
  j := LinearIsometry.id
  basis := s.b

#print axioms integration
#print axioms first
end Resolution
end
end Bolza.Quasi.Surface
