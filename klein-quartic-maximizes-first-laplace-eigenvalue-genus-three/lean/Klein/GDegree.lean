import GDTrial
import FourteenDegreeProjection

/-! # Localizing a competitor in the harmonic ball

The harmonic differential is only required at the center.  The
endpoint marking supplies the 21 names.  The frame inequality on
the outer sphere excludes every point of the coordinate segment,
so degree gives a lift of the endpoint.  Applying the sharper
annulus obstruction to this lift proves the radius bound. -/
namespace Klein
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Geometric input. The upper estimates on the annulus need not
be the lengths themselves. Each trial estimate dominates a marked
length, with no ordering or continuous choice required. -/
structure MetricCase (X M E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K x : X) (ls : ℕ → ℝ) where
  P : E → M
  forget : M → X
  base : forget (P 0) = K
  target : M
  finish : forget target = x
  C : FenchelNielsen M
  J : E ≃L[ℝ] (Fin 12 → ℝ)
  continuous : ContinuousOn (C.coord ∘ P) (Metric.closedBall (0:E) 0.14)
  derivative : HasFDerivAt (C.coord ∘ P) (J : E →L[ℝ] (Fin 12 → ℝ)) 0
  L : ℝ
  reference : Box.Reference L (C.coord (P 0))
  marked : Box.Endpoint (C.coord target) ls
  trial : ∀ h : E, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 → Nonempty (Core.Trial ‖h‖ L (C.coord (P h)))

namespace MetricCase
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {ls : ℕ → ℝ} {eig : X → ℝ} (a : MetricCase X M E K x ls)

theorem comparison (h : E) (hl : 0.065 ≤ ‖h‖) (hu : ‖h‖ ≤ 0.14) :
    ∃ u : ℕ → ℝ, Nonempty (LengthComparison ‖h‖ u a.L) ∧
      ∀ i ∈ Finset.range 21, Box.Dominates (a.C.coord (a.P h)) (u i) := by
  obtain ⟨r⟩ := a.trial h hl hu
  exact ⟨_,⟨r.comparison (by linarith only [a.reference.bounds.1]) (by linarith only [hl]) hu⟩,r.marked⟩

theorem narrow (h : E) (hu : ‖h‖ ≤ 0.14) (hi : Box.Above (a.C.coord (a.P h))) :
    ‖h‖ < 0.065 := by
  by_contra! low
  obtain ⟨u,⟨t⟩,test⟩ := a.comparison h low hu
  have fr := t.frame (norm_nonneg _) (by linarith only [hu]) (by linarith only [a.reference.gap])
  exact annulus fr low (by linarith only [hu]) a.reference.gap
    (fun i hi' => hi.lower (a.C.valid _) (test i hi'))

theorem unique (small : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → eig K ≤ eig (a.forget (a.P h)) → False)
    (h : E) (hu : ‖h‖ ≤ 0.14) (e : a.P h = a.P 0) : h = 0 := by
  have ht := a.narrow h hu (by rw [e]; exact a.reference.above)
  by_contra hn
  exact small h (norm_pos_iff.mpr hn) ht.le (by rw [e,a.base])

theorem avoid (high : Box.Above (a.C.coord a.target))
    (near : Box.Close (a.C.coord a.target) (a.C.coord (a.P 0)))
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (h : E) (e : ‖h‖ = 0.14) :
    a.P h ≠ a.C.path (a.P 0) a.target s := by
  intro hit
  obtain ⟨u,⟨t⟩,test⟩ := a.comparison h (by rw [e]; norm_num) e.le
  have fr := t.frame (norm_nonneg _) (by linarith only [e]) (by linarith only [a.reference.gap])
  rw [e] at fr
  obtain ⟨i,hi,bad⟩ := innerSphere fr
  have p : Box.Positive (a.C.coord (a.P h)) := a.C.valid _
  have m := test i hi
  rw [hit,a.C.segment _ _ s hs] at p m
  exact not_lt_of_ge bad.le (Box.guard_length a.reference high near s hs p m)

variable [FiniteDimensional ℝ E]

/-- Only the reference fiber uses the local spectral comparison. No
inequality between the eigenvalues at the two endpoints is needed. -/
theorem localize (D : BrouwerDegree E) (sys : ∀ i, 3.92932 < ls i)
    (sorted : Monotone ls) (last : ls 18 < 4.19)
    (small : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → eig K ≤ eig (a.forget (a.P h)) → False) :
    ∃ h : E, a.forget (a.P h) = x ∧ ‖h‖ ≤ 0.065 := by
  obtain ⟨loc⟩ := a.marked.location (a.C.valid _)
  have hi := loc.above sys
  have close := loc.close a.reference sorted sys last
  obtain ⟨h,hb,hp⟩ := a.C.endpoint a.P a.target a.J a.continuous a.derivative D
    (a.unique small) (a.avoid hi close)
  exact ⟨h,by rw [hp,a.finish],(a.narrow h hb.le (by rw [hp]; exact hi)).le⟩

theorem rigid (D : BrouwerDegree E) (sys : ∀ i, 3.92932 < ls i) (hx : eig K ≤ eig x)
    (sorted : Monotone ls) (last : ls 18 < 4.19)
    (small : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → eig K ≤ eig (a.forget (a.P h)) → False) :
    x = K := by
  obtain ⟨h,he,hn⟩ := a.localize (eig:=eig) D sys sorted last small
  have ez : h = 0 := by
    by_contra ne
    exact small h (norm_pos_iff.mpr ne) hn (by rwa [he])
  rw [← he,ez,a.base]

#print axioms avoid
#print axioms localize
#print axioms rigid
end MetricCase
end
end Klein
