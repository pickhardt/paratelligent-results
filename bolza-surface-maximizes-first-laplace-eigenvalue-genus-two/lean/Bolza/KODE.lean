import KODERec
import KODEPower

/-! # The local complex fundamental system

Each initial vector gives a local holomorphic solution of u′ = v,
v′ = q u. In particular the two coordinate vectors give the two
columns needed in the projective disk coordinate.
-/
namespace Bolza.Quasi.Surface.Curv
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

theorem fundamental {q : ℂ → ℂ} (h : AnalyticAt ℂ q 0) (a b : ℂ) :
    ∃ u v : ℂ → ℂ, u 0 = a ∧ v 0 = b ∧
      ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt u (v t) t ∧ HasDerivAt v (q t * u t) t := by
  obtain ⟨Q,R,hr,hq,g⟩ := ODE.expand h
  obtain ⟨U,V,C,_,u₀,v₀,eu,ev,hu,hv⟩ := rec_coeff hr hq a b
  obtain ⟨u,zu,du⟩ := ODE.realize hr hu
  obtain ⟨v,zv,dv⟩ := ODE.realize hr hv
  refine ⟨u,v,zu.trans u₀,zv.trans v₀,?_⟩
  filter_upwards [g,du,dv] with t s f k
  constructor
  · simpa only [eu,k.1.tsum_eq] using f.2
  · simpa only [ev,ODE.product s f.1] using k.2

#print axioms fundamental
end
end Bolza.Quasi.Surface.Curv
