import MomentOrbit
import MomentData

/-! # Adjoining the three actual scalar fields

A change of tangent frame fixes the scalar entries. Their transformation
law therefore combines directly with those of the gradient and weight
fields. -/
namespace Bolza.Moment
open Quasi Quasi.Mirrors MeasureTheory Quasi.Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def State.values (s : State) (u : Fin 3 → ℝ) : State := {s with u := u}

theorem Framed.values {s t : State} (h : Framed s t) (u : Fin 3 → ℝ) :
    Framed (s.values u) (t.values u) := by
  obtain ⟨b,hb,hb'⟩ := h
  refine ⟨b,hb,?_⟩
  rcases hb' with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

namespace Data
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (d : Data μ) (v : Scalars μ)

theorem law {a : Frame μ} (h : Covariant a (d.tensors false))
    (u : Law a (fun i => (v i).poly) T) : Covariant a (d.raw v) := by
  intro i
  filter_upwards [h i,u i] with z hz uz
  change Framed ((d.tensors false (a.g i z)).values (fun j => (v j).poly (a.g i z))) _
  rw [show (fun j => (v j).poly (a.g i z)) =
    T i (fun j => (v j).poly z) from funext uz]
  exact hz.values _

theorem base {x : X} {s : State} (h : Framed (d.tensors false x) (s.values 0))
    (u : ∀ i, (v i).poly x = s.u i) : Framed (d.raw v x) s := by
  change Framed ((d.tensors false x).values (fun j => (v j).poly x)) _
  rw [show (fun i => (v i).poly x) = s.u from funext u]
  exact h.values s.u
end Data

attribute [local instance] Model.meas Model.finite
variable {m : Model} {g : Frame m.μ} (a : TriangleCover m Triangle.P Triangle.Q)
    (d : Data m.μ) (v : Scalars m.μ)

def LocalFields : Prop :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, Framed (d.tensors false (a.tiles.atPoint 0 x y))
    ((reference Cub.actual x y).values 0)

theorem from_base (h : Covariant g (d.tensors false)) (words : Words a.tiles g)
    (u : Law g (fun i => (v i).poly) T) (b : Base a.tiles (fun i => (v i).poly)
      (fun x y i => Cub.Trace.T x y i / Cub.actual.f))
    (e : LocalFields a d) : OnTiles a Cub.actual (d.raw v) := by
  apply (d.law v h u).onTiles words
  filter_upwards [b,e] with x hx ex
  filter_upwards [hx,ex] with y hy ey
  exact d.base v ey hy

#print axioms from_base
end
end Bolza.Moment
