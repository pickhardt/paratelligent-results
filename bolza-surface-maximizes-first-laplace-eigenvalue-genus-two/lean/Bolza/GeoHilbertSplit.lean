import GeoHilbertBasis

/-!
Pass Stokes from the smooth tests to the completion. The weak Weyl lemma
and Riemann–Roch identify the orthogonal complement of the exact forms.
Completeness of the Dirichlet space supplies the closed-range assertion.
-/
namespace Bolza.GeoHilbert.Data
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (d : Data U W)

private theorem extend {f g : W → ℂ} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ w ∈ d.tests, f w = g w) (x : W) : f x = g x :=
  closure_minimal (t := {w | f w = g w}) (fun w hw => e w hw)
    (isClosed_eq hf hg) (d.dense x)

theorem stokes_all (w z : W) : ⟪d.del (d.J z),d.del w⟫_ℂ = ⟪d.del (d.J w),d.del z⟫_ℂ := by
  have h := d.del.continuous.comp d.J.continuous
  apply d.extend (f := fun u => ⟪d.del (d.J z),d.del u⟫_ℂ)
    (g := fun u => ⟪d.del (d.J u),d.del z⟫_ℂ)
    (continuous_const.inner d.del.continuous) (h.inner continuous_const) _ w
  intro v hv
  exact d.extend (f := fun u => ⟪d.del (d.J u),d.del v⟫_ℂ)
    (g := fun u => ⟪d.del (d.J v),d.del u⟫_ℂ)
    (h.inner continuous_const) (continuous_const.inner d.del.continuous) (d.stokes v hv) z

theorem closed_all (i : Fin 2) (w : W) : ⟪d.eta i,d.del w⟫_ℂ = 0 :=
  d.extend (f := fun u => ⟪d.eta i,d.del u⟫_ℂ) (g := fun _ => 0)
    (continuous_const.inner d.del.continuous) continuous_const (d.closed i) w

theorem closed_embed (w : W) (z : PeriodHodge.Pair) : ⟪d.embed z,d.del w⟫_ℂ = 0 := by
  simp [embed, inner_add_left, inner_smul_left, d.closed_all]

theorem span_hol : Submodule.span ℂ (Set.range d.eta) = d.hol := by
  letI : FiniteDimensional ℂ d.hol :=
    FiniteDimensional.of_finrank_pos (by rw [d.riemannRoch]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact d.weyl _ (d.closed i)
  · rw [finrank_span_eq_card d.orthonormal.linearIndependent, Fintype.card_fin,
      d.riemannRoch]

theorem hol_iff (x : U) : x ∈ d.hol ↔ ∃ z, x = d.embed z := by
  have h : Set.range d.eta = {d.eta 0,d.eta 1} := by
    ext y
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  rw [← d.span_hol, h, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨![conj a, conj b], by simp [embed]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨conj (z 0),conj (z 1),rfl⟩

theorem orthogonal_eq_hol : (LinearMap.range d.del.toLinearMap)ᗮ = d.hol := by
  ext x
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h
    exact d.weyl x fun w _ => h (d.del w) ⟨w,rfl⟩
  · intro h
    obtain ⟨z,rfl⟩ := (d.hol_iff x).mp h
    rintro _ ⟨w,rfl⟩
    exact d.closed_embed w z

theorem split [CompleteSpace W] (v : U) :
    ∃ w z, v = d.del (d.J w) + d.embed z := by
  let K := LinearMap.range d.del.toLinearMap
  have c : IsComplete (K : Set U) := d.del.isometry.isUniformInducing.isComplete_range
  letI : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr c
  obtain ⟨_,⟨w,rfl⟩,y,hy,eq⟩ := K.exists_add_mem_mem_orthogonal v
  change y ∈ (LinearMap.range d.del.toLinearMap)ᗮ at hy
  rw [d.orthogonal_eq_hol, d.hol_iff] at hy
  obtain ⟨z,rfl⟩ := hy
  exact ⟨d.J w,z,by rw [d.involution]; exact eq⟩

#print axioms stokes_all
#print axioms orthogonal_eq_hol
#print axioms split
end
end Bolza.GeoHilbert.Data
