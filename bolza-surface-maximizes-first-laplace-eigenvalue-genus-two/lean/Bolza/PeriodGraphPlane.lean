import PeriodGraphFrame
import PeriodHodgeClass

/-! Equality of the two marked holomorphic planes. The top block of the
transported matrix is invertible, so every graph vector is represented
by a combination of the two transported columns. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1600000

def transportColumn (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) (j : Fin 2) :
    PeriodHodge.Cohom := (fun i => top C i j, fun i => bottom C S u i j)

def transportPlane (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) : PeriodHodge.Plane :=
  Submodule.span ℂ (Set.range (transportColumn C S u))

/-- Vanishing of the symplectic pairing in the Hodge coordinates. -/
def CupIsotropic (L : PeriodHodge.Plane) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x.1 0 * y.2 0 + x.1 1 * y.2 1 = y.1 0 * x.2 0 + y.1 1 * x.2 1

variable {C : ℕ → ℕ → ℂ} {S : ℝ} {u : Pair}

theorem transport_mem (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) (j : Fin 2) :
    transportColumn C S u j ∈ transportPlane C S u :=
  Submodule.subset_span ⟨j,rfl⟩

theorem isotropic_of_plane (h : CupIsotropic (transportPlane C S u)) :
    Isotropic (top C) (bottom C S u) :=
  h _ (transport_mem C S u 0) _ (transport_mem C S u 1)

namespace Frame
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge H U V Y W} (f : Frame d)

theorem target_plane (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : Isotropic (top C) (bottom C S u)) :
    d.periodPlane (f.target C S u) = transportPlane C S u := by
  have line (z : PeriodHodge.Cohom) : z ∈ d.periodPlane (f.target C S u) ↔
      ∀ j : Fin 2, z.2 j = z.1 0 * matrix C S u j 0 + z.1 1 * matrix C S u j 1 := by
    rw [d.mem_plane_iff]
    simp only [f.target_entry hc hs hi]
  apply le_antisymm
  · intro z hz
    obtain ⟨a,b,h⟩ := top_surjective hc z.1
    have eq : z = a • transportColumn C S u 0 + b • transportColumn C S u 1 := by
      refine Prod.ext ?_ ?_
      · funext i
        exact (h i).symm
      · funext i
        change z.2 i = a * bottom C S u i 0 + b * bottom C S u i 1
        rw [(line z).mp hz i,← h 0,← h 1,matrix_eval hc hs u,matrix_eval hc hs u]
        ring
    rw [eq]
    exact (transportPlane C S u).add_mem
      ((transportPlane C S u).smul_mem a (transport_mem _ _ _ 0))
      ((transportPlane C S u).smul_mem b (transport_mem _ _ _ 1))
  · apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    exact (line _).mpr (fun i => matrix_eval hc hs u i j)

#print axioms isotropic_of_plane
#print axioms target_plane
end Frame
end
end Bolza.PC
