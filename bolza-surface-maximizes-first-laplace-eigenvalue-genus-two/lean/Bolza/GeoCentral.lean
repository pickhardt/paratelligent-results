import GeoSmooth

/-! A central fiber in raw symplectic coordinates. The meromorphic
comparison here is for an arbitrary loop. The holomorphic bilinear
identity is deduced from the ordinary closed form identity and
integration in the two sheets. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

structure Homology where
  basis : Fin 4 → Cycle
  classOf : Cycle → Lattice
  deRham : ∀ f : Bilinear.Diff, Bilinear.Regular f → Nonempty (Bilinear.Expansion f) →
    ∀ c : Cycle, (∑ k, (classOf c k : ℂ) * Bilinear.rawPeriods basis f k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv c.x t * f (c.x t) (c.y t)
  bilinear : ∀ f g : Bilinear.Diff, Bilinear.Regular f → Bilinear.Regular g →
    ∀ (a : Bilinear.Expansion f) (b : Bilinear.Expansion g), (∀ k < 0, a.coeff k = 0) →
      Bilinear.cross (Bilinear.rawPeriods basis f) (Bilinear.rawPeriods basis g) =
        2 * (Real.pi:ℂ) * Complex.I * Bilinear.productResidue a.coeff b.coeff

namespace Homology
variable (d : Homology)

def cycles : Curves := fun i => d.classOf (circles i)

def data : Bilinear.Data (evaluate d.cycles) where
  basis := d.basis
  deRham f h e := funext fun i => d.deRham f h e (circles i)
  bilinear := d.bilinear

def reference : Reference where
  γ := d.cycles
  raw j := d.data.raw j.val
  values j i := congrFun (d.data.comparison ⟨j.val,by omega⟩) i
end Homology

structure Central (X U A : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] where
  fiber : X → PeriodSpace
  base : X
  homology : Homology
  smooth : Smooth homology.reference U A
  hodge : ∀ y ∈ smooth.hol, smooth.periods (y,0) ∈ (fiber base).hol
  differential : Bilinear.Diff → U
  holomorphic : ∀ f, Bilinear.Holomorphic f → differential f ∈ smooth.hol
  integrate : ∀ f, Bilinear.Holomorphic f →
    smooth.periods (differential f,0) = Bilinear.rawPeriods homology.basis f
  area : ∀ f g, Bilinear.Holomorphic f → Bilinear.Holomorphic g →
    ⟪differential g,differential f⟫_ℂ = twoSheets f g

namespace Central
variable {X U A : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] (c : Central X U A)

def family : Family X where
  fiber := c.fiber
  base := c.base
  γ := c.homology.cycles
  meromorphic := c.homology.data
  regular f h := (c.integrate f h) ▸ c.hodge _ (c.holomorphic f h)
  riemann f g hf hg := by
    have x := c.smooth.hol_closed _ (c.holomorphic f hf)
    have y := c.smooth.hol_closed _ (c.holomorphic g hg)
    have v := c.smooth.conjugate _ y
    have e := c.smooth.riemann _ _ x v.1
    rw [v.2,c.integrate _ hf,c.integrate _ hg,wedge] at e
    simp only [Prod.fst_swap, Prod.snd_swap,inner_zero_left,sub_zero,c.area f g hf hg] at e
    exact e

theorem agree : c.family.ref = c.homology.reference := rfl

#print axioms Homology.data
#print axioms family
#print axioms agree
end Central
end
end Bolza.Geo
