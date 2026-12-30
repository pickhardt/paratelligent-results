import UPlace

/-! Local reduction to the closed triangle. Near x, only walls through x
can be violated, so their reflections suffice to fold a local orbit. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 29000

private theorem local_wall {x : ℂ} (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : f x ≤ g x) (n : Fin 3) (a : f x = g x → (DeckFrame.wall n).atZ x = x) :
    ∀ᶠ z in 𝓝 x, f z ≤ g z ∨ (DeckFrame.wall n).atZ x = x := by
  rcases h.eq_or_lt with e|e
  · exact Filter.Eventually.of_forall fun _ => Or.inr (a e)
  · filter_upwards [(isOpen_lt hf hg).mem_nhds e] with z hz
    exact Or.inl (le_of_lt hz)

theorem star_reduce {x : ℂ} (hx : x ∈ region) :
    ∃ U ∈ 𝓝 x, ∀ E : Set ℂ, E ⊆ U → (∀ z ∈ E, ‖z‖ < 1) →
      (∃ z ∈ E, ∀ w ∈ E, ‖z‖ ≤ ‖w‖) →
      (∀ n : Fin 3, (DeckFrame.wall n).atZ x = x → ∀ z ∈ E, (DeckFrame.wall n).atZ z ∈ E) →
        ∃ z ∈ E, z ∈ region := by
  have re := local_wall (x:=x) (fun _ => 0) Complex.re continuous_const Complex.continuous_re
    hx.2.1 2 (by
      intro e
      change DeckFrame.w2.atZ x = x
      rw [DeckFrame.wall2]
      apply Complex.ext <;> simp [show x.re = 0 from e.symm])
  have im := local_wall (x:=x) (fun _ => 0) Complex.im continuous_const Complex.continuous_im
    hx.2.2.1 1 (by
      intro e
      change DeckFrame.w1.atZ x = x
      rw [DeckFrame.wall1]
      apply Complex.ext <;> simp [show x.im = 0 from e.symm])
  have arc := local_wall (x:=x) (fun z => 2*(z.re+t eta*z.im))
    (fun z => Real.sqrt (t eta^2-3)*(1+‖z‖^2)) (by fun_prop) (by fun_prop) hx.2.2.2 0 (by
      intro e
      change DeckFrame.w0.atZ x = x
      rw [DeckFrame.wall0]
      exact (side_fixed hx.1).mpr e)
  refine ⟨_,re.and (im.and arc),?_⟩
  intro E s nz lo stab
  have right : ∃ z ∈ E, 0 ≤ z.re ∧ ∀ w ∈ E, ‖z‖ ≤ ‖w‖ := by
    obtain ⟨z,e,h⟩ := lo
    rcases le_or_gt 0 z.re with p|p
    · exact ⟨z,e,p,h⟩
    · have m := stab 2 ((s e).1.resolve_left (not_le.mpr p)) z e
      change DeckFrame.w2.atZ z ∈ E at m
      rw [DeckFrame.wall2] at m
      exact ⟨_,m,by simpa using p.le,by simpa using h⟩
  have both : ∃ z ∈ E, 0 ≤ z.re ∧ 0 ≤ z.im ∧ ∀ w ∈ E, ‖z‖ ≤ ‖w‖ := by
    obtain ⟨z,e,a,h⟩ := right
    rcases le_or_gt 0 z.im with p|p
    · exact ⟨z,e,a,p,h⟩
    · have m := stab 1 ((s e).2.1.resolve_left (not_le.mpr p)) z e
      change DeckFrame.w1.atZ z ∈ E at m
      rw [DeckFrame.wall1] at m
      exact ⟨_,m,by simpa using a,by simpa using p.le,by simpa using h⟩
  obtain ⟨z,e,a,b,h⟩ := both
  refine ⟨z,e,?_⟩
  rcases (s e).2.2 with p|p
  · exact ⟨nz z e,a,b,p⟩
  · have m := stab 0 p z e
    change DeckFrame.w0.atZ z ∈ E at m
    rw [DeckFrame.wall0] at m
    exact in_region (nz z e) a b (h _ m)

#print axioms star_reduce
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
