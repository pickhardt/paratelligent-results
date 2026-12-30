import EFaces
import ERead
import ELength
import CTiling

/-! # Rigidity of the unsigned one-eighth marking

All statements up to and including the short-loop alternative use only
the tetrahedral gluing and cuff data. To apply the last theorem to a
named surface one supplies its geometric decomposition and systolic
lower bound. No preferred sign or choice of seam feet is required.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {p : Marking} {Y : Type} [MetricSpace Y]

theorem clearance : 3.91 + 0.02594 < 8*scale := by
  linarith only [scale_bounds.1]

theorem reference_foot : FootData reference := by
  constructor
  · intro i
    rw [width,coords,if_pos]
    exact Nat.mod_lt _ (by decide)
  · intro i
    refine ⟨0,0,Or.inl rfl,Or.inl rfl,0,?_⟩
    rw [shift,coords,if_neg]
    · simp [abs_of_pos scale_pos]
    · simp [Box.Tetra.twist]

theorem forced_readings (h : FootData p) (e : Y ≃ᵢ Glued p)
    {L : ℝ} (s : SystolicBound Y L) (hs : 3.91 < L)
    {d : Fin 6 → Code} (hd : Reads p d) : Coherent d := by
  rcases coherent_or_short p h.hw d hd with good | bad
  · exact good
  · exact ((not_le.mpr hs) ((bad.image e.symm).excludes s)).elim

/-- An unconditional disjunction in terms of the intrinsic path length. -/
theorem reference_or_short (h : FootData p) (e : Y ≃ᵢ Glued p) :
    Nonempty (Y ≃ᵢ Glued reference) ∨
    ∃ (x : Y) (l : Path x x), ¬ l.Homotopic (.refl x) ∧
      eVariationOn l univ ≤ ENNReal.ofReal 3.91 := by
  obtain ⟨d,hd⟩ := h.reads
  rcases coherent_or_short p h.hw d hd with good | bad
  · obtain ⟨i⟩ := isometric_reference h.hw hd good
    exact .inl ⟨e.trans i⟩
  · exact .inr (bad.image e.symm).essential

theorem identify (h : FootData p) (e : Y ≃ᵢ Glued p)
    {L : ℝ} (s : SystolicBound Y L) (hs : 3.91 < L) :
    Nonempty (Y ≃ᵢ Glued reference) := by
  obtain ⟨d,hd⟩ := h.reads
  obtain ⟨i⟩ := isometric_reference h.hw hd (forced_readings h e s hs hd)
  exact ⟨e.trans i⟩

theorem rigid_marking (h : FootData p)
    {L : ℝ} (s : SystolicBound (Glued p) L) (hs : 3.91 < L) :
    Nonempty (Glued p ≃ᵢ Glued reference) :=
  identify h (IsometryEquiv.refl _) s hs

/-- The reference scale in the conventional analytic normalization. -/
theorem systole_formula :
    8 * invCosh (1/2 + cos (2*π/7)) = 8*scale := by
  rw [← polygon,inverse_cosh scale_pos.le]

/-- The direction of every gluing is inferred from unsigned offsets and
the lower bound for lengths of essential loops. -/
theorem identify_tiled (g : Segments Y) (t : Tiling p Y) (h : FootData p)
    (s : SystolicBound Y (8 * invCosh (1/2 + cos (2*π/7)))) :
    Nonempty (Y ≃ᵢ Glued reference) := by
  rw [systole_formula] at s
  exact identify h (t.equivalence g) s (by linarith only [clearance])

#print axioms reference_or_short
#print axioms forced_readings
#print axioms rigid_marking
#print axioms identify_tiled
end
end Klein.Hexagonal.KleinMap
