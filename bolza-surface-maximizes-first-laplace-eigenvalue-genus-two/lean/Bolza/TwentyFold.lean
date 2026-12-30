import TwentySix

/-! # Folding a disk into the fundamental angular sector

The dihedral orbit consists of two rotation orbits. Reversing any
rotation takes at most seven turns, and reflection reverses their order.
At a real point the two orbits coincide. -/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 1500000

private theorem eight (z : ℂ) : spin^[8] z = z := by
  change spin (spin (spin (spin (spin (spin (spin (spin z))))))) = z
  rw [spin_four,spin_four,neg_neg]

private theorem reverse_spin (n : ℕ) (z : ℂ) :
    spin^[n] (star (spin^[n] z)) = star z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply',spin_star_spin,ih]

private theorem rewind (n : ℕ) (hn : n < 8) :
    ∃ m : ℕ, m < 8 ∧ ∀ w : ℂ, spin^[m] (spin^[n] w) = w := by
  by_cases h : n = 0
  · subst n
    exact ⟨0,by decide,fun _ => rfl⟩
  refine ⟨8-n,by omega,?_⟩
  intro w
  rw [← Function.iterate_add_apply,show 8-n+n = 8 by omega,eight]

theorem fold (z : ℂ) (nz : z ≠ 0) :
    ∃ k : Fin 16, 0 < (diskSpin k z).re ∧ 0 ≤ (diskSpin k z).im ∧
      (diskSpin k z).im ≤ Triangle.b * (diskSpin k z).re := by
  let S : Set ℂ := {w | ∃ u : ℂ, (u = z ∨ u = star z) ∧ ∃ n : ℕ, n < 8 ∧ spin^[n] u = w}
  have rot : ∀ w ∈ S, spin w ∈ S := by
    rintro _ ⟨u,hu,n,hn,rfl⟩
    refine ⟨u,hu,?_⟩
    rw [← Function.iterate_succ_apply' spin n u]
    by_cases l : n+1 < 8
    · exact ⟨n+1,l,rfl⟩
    · rw [show n.succ = 8 by omega,eight]
      exact ⟨0,by decide,rfl⟩
  have flip : ∀ w ∈ S, star w ∈ S := by
    rintro _ ⟨u,hu,n,hn,rfl⟩
    obtain ⟨m,hm,e⟩ := rewind n hn
    refine ⟨star u,?_,m,hm,?_⟩
    · rcases hu with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (star_star _)
    · exact (congrArg (spin^[m]) (reverse_spin n u).symm).trans (e _)
  obtain ⟨_,⟨u,hu,n,hn,rfl⟩,_,h⟩ := wedge S rot flip
    (show z ∈ S from ⟨z,Or.inl rfl,0,by decide,rfl⟩) nz
  rcases hu with rfl|rfl
  · refine ⟨⟨n,by omega⟩,?_⟩
    simpa only [diskSpin,if_pos hn,Nat.mod_eq_of_lt hn] using h
  · refine ⟨⟨n+8,by omega⟩,?_⟩
    simpa only [diskSpin,if_neg (show ¬ n+8 < 8 by omega),Nat.add_mod_right,
      Nat.mod_eq_of_lt hn] using h

theorem unfold_a {z : ℂ} (k : Fin 16) (a : diskSpin k z = (Triangle.a : ℂ)) :
    ∃ i : Fin 8, z = spin^[i.val] (Triangle.a : ℂ) := by
  unfold diskSpin at a
  have n : k.val % 8 < 8 := Nat.mod_lt _ (by decide)
  split at a
  · obtain ⟨m,hm,e⟩ := rewind _ n
    exact ⟨⟨m,hm⟩,(e z).symm.trans (congrArg (spin^[m]) a)⟩
  · have h := reverse_spin (k.val % 8) (star z)
    rw [a,star_star,show star (Triangle.a:ℂ) = Triangle.a from Complex.conj_ofReal _] at h
    exact ⟨⟨_,n⟩,h.symm⟩

#print axioms fold
#print axioms unfold_a
end
end Bolza.Quasi.Mirrors
