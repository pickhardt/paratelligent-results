import MomentDisk
import MomentCover
import MomentSize
import TwentySix
import TwentyMatch

/-! # Control of the density from one reference sector

The pointwise bound for the radial polynomials propagates by the
generator laws. This proves the sharper averaged bound needed for
the mass pairing. The corrected estimate then follows by perturbation.
-/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite
variable {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    (s : Seed m.μ) {g : Frame m.μ}

def Sector : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    (s.atX false (a.chart 0 z)).Align (disk Cub.actual (Triangle.cpx z))

def Reach (g : Frame m.μ) : Prop :=
  ∀ k, ∃ w : List (Fin 3), ∀ z, a.chart k z = g.act w (a.chart 0 z)

theorem Reach.words (h : Reach a g) : Words a.tiles g := by
  choose w hw using h
  exact ⟨w,Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
    fun k => hw k _⟩

theorem Framed.density {u v : State} (h : Framed u v) : u.density = v.density := by
  obtain ⟨_,_,rfl|rfl⟩ := h <;> rfl

theorem Seed.density_word {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : Frame μ} {p : Seed μ} (h : p.Law f) (w : List (Fin 3)) :
    ∀ᵐ x ∂μ, rms (p.atX false (f.act w x)).q = rms (p.atX false x).q := by
  induction w with
  | nil => exact Filter.Eventually.of_forall (fun _ => rfl)
  | cons i w ih =>
    filter_upwards [(f.preserves w).quasiMeasurePreserving.ae (h false i),ih] with x e t
    exact Eq.trans (e.act false).density t

theorem raw_upper (reach : Reach a g) (h : s.Law g) (k : Sector a s)
    (norm : 0.011729 ≤ 3*Cub.actual.q^2 ∧ 3*Cub.actual.q^2 ≤ 0.011730) :
    ∀ᵐ x ∂m.μ, rms (s.atX false x).q ≤ 0.09519 := by
  apply of_tiles a _ s.raw_meas
  intro j
  obtain ⟨w,hw⟩ := reach j
  have move : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      rms (s.atX false (g.act w (a.chart 0 z))).q = rms (s.atX false (a.chart 0 z)).q := by
    have he : ∀ᵐ x ∂(Triangle.area Triangle.P Triangle.Q).map (a.chart 0),
        rms (s.atX false (g.act w x)).q = rms (s.atX false x).q := by
      rw [(a.maps 0).map_eq]
      exact ae_restrict_of_ae (Seed.density_word h w)
    exact ae_of_ae_map (a.maps 0).measurable.aemeasurable he
  filter_upwards [move,k,Surface.Layout.full_triangle] with z e b hz
  rw [hw,e]
  have small : ‖Triangle.cpx z‖^2 ≤ 0.17 := by
    rw [Triangle.radius]
    exact Triangle.bound17 hz
  exact le_trans (b.framed false).density.le (disk_upper _ small _ norm)

theorem sector_local (size : s.Size) (base : Sector a s)
    (u : Cert.gradientTest = true) (v : Cert.muTest = true) : LocalFields a (s.data size) := by
  filter_upwards [a.valid.lift_ae base,a.ae 0 (s.tensors size false)] with x hx ex
  filter_upwards [hx,ex] with y hy ey
  rw [ey,← disk_reference u v]
  exact hy.framed false

#print axioms raw_upper
#print axioms sector_local
end
end Bolza.Moment
