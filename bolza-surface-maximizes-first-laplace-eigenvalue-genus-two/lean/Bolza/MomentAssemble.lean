import MomentIntegrals
import MomentNorms
import MomentCompression
import MomentOrbit

/-! # The five polynomial moments from local fields

The normalized scalar samples come from the surface construction.
The polynomial weights and gradients need only be specified on the
base sector. The corrected fields enter through the symmetry laws
and the sample errors, with no integral identities assumed. -/
namespace Bolza.Moment.Data
open MeasureTheory First Deformation Quasi Quasi.Mirrors Quasi.Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite
variable {m : Model} (d : Data m.μ) (v : Scalars m.μ)
    {a : TriangleCover m Triangle.P Triangle.Q} {g : Frame m.μ}

theorem moments (o : d.Orth) (h : OnTiles a Cub.actual (d.raw v)) :
    (d.fields o v).PolynomialMoments := by
  constructor
  · obtain ⟨hi,e⟩ := d.signed_integral o v
    exact e.trans (h.transfer State.signed (fun t => t.1) hi _ _ (ref_signed _))
  · obtain ⟨hi,e⟩ := d.energy_integral o v
    exact e.trans (h.transfer State.energy (fun t => t.2.1) hi _ _ (ref_energy _))
  · obtain ⟨hi,e⟩ := d.scalar_integral o v
    exact e.trans (h.transfer State.scalar (fun t => t.2.2.1) hi _ _
      (fun x y _ => ref_scalar _ x y))
  · obtain ⟨hi,e⟩ := d.coupling_integral o v
    exact e.trans (h.transfer State.coupling (fun t => t.2.2.2.1) hi _ _ (ref_coupling _))
  · obtain ⟨hi,e⟩ := d.pairEnergy_integral o v
    exact e.trans (h.transfer State.pairEnergy (fun t => t.2.2.2.2) hi _ _ (ref_pair _))

def companions (cov : ∀ b, Covariant g (d.tensors b))
    (h : OnTiles a Cub.actual (d.raw v)) : Companions v := by
  let o := d.orth cov
  have par := d.parity o v (cov true)
  exact ⟨d.partners o,d.moments (m:=m) v o h,par.1,par.2⟩

#print axioms moments
#print axioms companions
end
end Bolza.Moment.Data
