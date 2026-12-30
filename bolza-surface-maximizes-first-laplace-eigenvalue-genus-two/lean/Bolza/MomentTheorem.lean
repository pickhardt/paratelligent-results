import MomentAssemble
import MomentSector

/-! # The five moment identities from one disk and three generators

This version separates the universal argument from the numerical
facts about the particular radial coefficients. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite
variable {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    (s : Seed m.μ) {g : Frame m.μ}
variable (v : Scalars m.μ)
    (reach : Reach a g) (law : s.Law g) (sector : Sector a s)
    (u : Quasi.Mirrors.Law g (fun i => (v i).poly) T)
    (b : Base a.tiles (fun i => (v i).poly) (fun x y i => Cub.Trace.T x y i / Cub.actual.f))

include reach law sector in
theorem control (norm : 0.011729 ≤ 3*Cub.actual.q^2 ∧ 3*Cub.actual.q^2 ≤ 0.011730)
    (hq : allowance.q ≤ 0.000001) : s.Size :=
  s.size_of_raw hq (raw_upper a s reach law sector norm)

include reach law sector u b in
theorem five (size : s.Size) (cert : Cert.gradientTest = true) (qcert : Cert.muTest = true) :
    ((s.data size).fields ((s.data size).orth (s.covariant law size)) v).PolynomialMoments := by
  apply Data.moments (m:=m) (a:=a)
  exact from_base a (s.data size) v (s.covariant law size false) (reach.words a)
    u b (sector_local a s size sector cert qcert)

def assemble (reach : Reach a g) (law : s.Law g) (sector : Sector a s)
    (u : Quasi.Mirrors.Law g (fun i => (v i).poly) T)
    (b : Base a.tiles (fun i => (v i).poly) (fun x y i => Cub.Trace.T x y i / Cub.actual.f))
    (norm : 0.011729 ≤ 3*Cub.actual.q^2 ∧ 3*Cub.actual.q^2 ≤ 0.011730)
    (hq : allowance.q ≤ 0.000001) (cert : Cert.gradientTest = true)
    (qcert : Cert.muTest = true) : Companions v := by
  let sz := control a s reach law sector norm hq
  let o := (s.data sz).orth (s.covariant law sz)
  have par := (s.data sz).parity o v (s.covariant law sz true)
  exact ⟨(s.data sz).partners o,five a s v reach law sector u b sz cert qcert,par.1,par.2⟩

#print axioms control
#print axioms five
#print axioms assemble
end
end Bolza.Moment
