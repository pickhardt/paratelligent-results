import MPiece
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Reading the next cuff from local sides
A label on the complement is constant along a connected open arc.
The only incidence input here concerns neighborhoods of a single
crossing, with no prescribed successor. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {t p k : ℕ} {e : ℤ}

def away (C : Cycles l) (rank : ℕ → ℕ) (c : Mark.L) : Set C.Point :=
  {z | ∀ i ∈ c, ∀ s, z ≠ C.path (rank i) s}

def interval (e : ℤ) (x y : ℝ) := {r : ℝ | (e:ℝ)*x < e*r ∧ (e:ℝ)*r < e*y}

theorem connected {x y : ℝ} (sg : Mark.Sign e) :
    IsPreconnected (interval e x y) := by
  rcases sg with rfl|rfl
  · simpa [interval,Set.Ioo] using (isPreconnected_Ioo (a:=x) (b:=y))
  · have h : interval (-1) x y = Set.Ioo y x := by
      ext z
      simp [interval,and_comm]
    rw [h]
    exact isPreconnected_Ioo

structure BanksAt (a : Anchored D) (rank : ℕ → ℕ) (c : Mark.L) (t : ℕ) (e : ℤ)
    (label : C.Point → Fin 4) : Prop where
  continuous : letI := quotient a
               letI : TopologicalSpace (Fin 4) := ⊥
               ContinuousOn label (away C rank c)
  after : ∀ p ∈ itineraryOf c t, ∀ r, (∃ s, C.path (rank t) r = C.path (rank p) s) →
    ∀ ε : ℝ, 0 < ε → ∃ u, 0 < e*(u-r) ∧ e*(u-r) < ε ∧
      label (C.path (rank t) u) = (Rim.sink c (circuitOf c t) p).1
  before : ∀ p ∈ itineraryOf c t, ∀ r, (∃ s, C.path (rank t) r = C.path (rank p) s) →
    ∀ ε : ℝ, 0 < ε → ∃ u, 0 < e*(r-u) ∧ e*(r-u) < ε ∧
      label (C.path (rank t) u) = (Rim.source c (circuitOf c t) p).1

theorem BanksAt.inside {label : C.Point → Fin 4} (L : BanksAt a rank c t e label)
    (J : Frames a) (sg : Mark.Sign e)
    (hp : p ∈ itineraryOf c t) (hk : k ∈ itineraryOf c t)
    {x y : ℝ} (A : Portion C rank c t e p k x y) :
    (Rim.sink c (circuitOf c t) p).1 = (Rim.source c (circuitOf c t) k).1 ∧
    ∀ z ∈ interval e x y, label (C.path (rank t) z) = (Rim.sink c (circuitOf c t) p).1 := by
  letI := quotient a
  letI : TopologicalSpace (Fin 4) := ⊥
  letI : DiscreteTopology (Fin 4) := discreteTopology_bot _
  have hc : Continuous (C.path (rank t)) := by
    have h := (deck_cover J).continuous.comp (line_cont J (rank t))
    rwa [show down a ∘ line a (rank t) = C.path (rank t) from funext (down_line a _)] at h
  have lab : ContinuousOn (label ∘ C.path (rank t)) (interval e x y) :=
    L.continuous.comp hc.continuousOn (fun z hz => A.inside z hz.1 hz.2)
  obtain ⟨u,u₀,u₁,q₀⟩ := L.after p hp x A.start _ A.extent.1
  obtain ⟨v,v₀,v₁,q₁⟩ := L.before k hk y A.finish _ A.extent.1
  have hu : u ∈ interval e x y := by
    unfold interval
    simp only [Set.mem_setOf_eq]
    constructor <;> linarith only [u₀,u₁]
  have hv : v ∈ interval e x y := by
    unfold interval
    simp only [Set.mem_setOf_eq]
    constructor <;> linarith only [v₀,v₁]
  exact ⟨q₀.symm.trans (((connected sg).constant lab hu hv).trans q₁),
    fun _ hz => ((connected sg).constant lab hz hu).trans q₀⟩

#print axioms BanksAt.inside
end Joint
end
end Klein.Pants.Weave.Paving
