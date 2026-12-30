import PeriodGraphResidue

/-! A monic cohomology column differs from the graph column by a
single common nonzero scalar. Its row factors are determined by the
residues, including the factor of three in the final row. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1700000

namespace Monic
variable {S : ℝ} (m : Monic S)

def column (C : ℕ → ℕ → ℂ) (j : Fin 2) : PeriodHodge.Cohom :=
  C 0 j.val • m.form 0 + C 1 j.val • m.form 1 +
  C 2 j.val • m.form 2 + C 3 j.val • m.form 3

def plane (C : ℕ → ℕ → ℂ) : PeriodHodge.Plane :=
  Submodule.span ℂ (Set.range (m.column C))

def phases : Pair := fun i =>
  (rowScale S (3-i.val) : ℂ) * (m.form (3-i.val)).2 i / m.scale

theorem units (hs : 1.42812 ≤ S) : ∀ i, ‖m.phases i‖ = 1 := by
  have q : 0 < S := by linarith only [hs]
  have p : 0 < ‖m.scale‖ := by
    by_contra! h
    have h0 := le_antisymm h (norm_nonneg _)
    have z := m.size
    rw [h0] at z
    linarith only [q,z]
  intro i
  unfold phases
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_eq_one_iff_eq p.ne']
  fin_cases i
  · change |3*S| * ‖(m.form 3).2 0‖ = ‖m.scale‖
    rw [abs_of_pos (by positivity : 0 < 3*S)]
    linarith only [congrArg (fun x : ℝ => x * ‖(m.form 3).2 0‖) m.size,congrArg (fun x : ℝ => ‖m.scale‖ * x) m.pairings.1]
  · change |S| * ‖(m.form 2).2 1‖ = ‖m.scale‖
    rw [abs_of_pos q]
    linarith only [congrArg (fun x : ℝ => x * ‖(m.form 2).2 1‖) m.size,congrArg (fun x : ℝ => ‖m.scale‖ * x) m.pairings.2]

private theorem nonzero (m : Monic S) : m.scale ≠ 0 := by
  intro h
  have a := m.pairings.2
  simp [h] at a

private theorem bottom_scale (m : Monic S) (C : ℕ → ℕ → ℂ) (hs : 1.42812 ≤ S)
    (i j : Fin 2) : m.scale * bottom C S m.phases i j =
      C (3-i.val) j.val * (m.form (3-i.val)).2 i := by
  have t : 0 < rowScale S (3-i.val) := by
    unfold rowScale
    split <;> linarith only [hs]
  have a : (rowScale S (3-i.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.ne'
  have b := m.nonzero
  unfold bottom phases
  field_simp
  ring

theorem column_eq (C : ℕ → ℕ → ℂ) (hs : 1.42812 ≤ S) (j : Fin 2) :
    m.column C j = m.scale • transportColumn C S m.phases j := by
  refine Prod.ext ?_ ?_
  · funext i
    change (m.column C j).1 i = m.scale * top C i j
    unfold column
    rw [m.zero,m.one,m.second,m.third]
    fin_cases i <;> simp [Pi.single_apply,top,mul_comm]
  · funext i
    change (m.column C j).2 i = m.scale * bottom C S m.phases i j
    rw [m.bottom_scale C hs]
    unfold column
    rw [m.zero,m.one,m.second,m.third]
    fin_cases i <;> simp [Pi.single_apply]

theorem plane_eq (C : ℕ → ℕ → ℂ) (hs : 1.42812 ≤ S) :
    m.plane C = transportPlane C S m.phases := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change m.column C j ∈ transportPlane C S m.phases
    rw [m.column_eq C hs j]
    exact (transportPlane C S m.phases).smul_mem m.scale (transport_mem _ _ _ j)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h : m.column C j ∈ m.plane C := Submodule.subset_span ⟨j,rfl⟩
    have a := (m.plane C).smul_mem m.scale⁻¹ h
    rw [m.column_eq C hs j, inv_smul_smul₀ m.nonzero] at a
    exact a

#print axioms units
#print axioms plane_eq
end Monic

namespace Frame
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge H U V Y W} (f : Frame d)
    {C : ℕ → ℕ → ℂ} {S : ℝ} (m : Monic S)

theorem monic_target_bound (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : CupIsotropic (m.plane C)) :
    ‖f.target C S m.phases‖^2 ≤ graphTarget := by
  rw [m.plane_eq C hs] at hi
  exact f.target_bound hc hs (m.units hs) (isotropic_of_plane hi)

theorem monic_target_plane (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : CupIsotropic (m.plane C)) :
    d.periodPlane (f.target C S m.phases) = m.plane C := by
  rw [m.plane_eq C hs] at hi ⊢
  exact f.target_plane hc hs (isotropic_of_plane hi)

#print axioms monic_target_bound
#print axioms monic_target_plane
end Frame
end
end Bolza.PC
