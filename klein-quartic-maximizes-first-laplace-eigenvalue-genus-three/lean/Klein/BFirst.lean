import BScale
import BVariance

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! No spectral existence or minimization hypothesis is needed for the collar. -/
theorem existence : Nonempty FirstMode := by
  obtain ⟨k,hk,p,h⟩ := shoot
  obtain ⟨w⟩ := p.rescale hk h
  obtain ⟨z,hz,zero,_,pos,neg⟩ := p.node hk h
  have pk : 0 < k := by linarith
  refine ⟨⟨k^2,by positivity,fun _ _ d c => estimate w (by positivity) d c,
    p.y,p.flux,p.contY,p.contFlux,p.yDeriv,(p.endpoints h).1,(p.endpoints h).2.1,
    p.fluxDeriv,z,hz,?_,?_,(p.endpoints h).2.2⟩⟩
  · intro x hx
    rcases hx.2.eq_or_lt with e|e
    · exact (e.symm ▸ zero : p.y x = 0).ge
    exact (pos x ⟨hx.1,e⟩).le
  · intro x hx
    rcases hx.1.eq_or_lt with e|e
    · exact (e ▸ zero : p.y x = 0).le
    exact (neg x ⟨e,hx.2⟩).le

def first : FirstMode := Classical.choice existence

theorem spectral_bound : first.ξ < 2.677930 := rayleigh first.neumann

#print axioms existence
#print axioms spectral_bound

end
end Klein.Sys.Shooting

