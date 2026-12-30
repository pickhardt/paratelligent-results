import TwentyLift
import TwentyOrbit
import NineteenMeasure

/-! # The angular frame for a pair of overlapping disks

The folding map is a rotation or a conjugated rotation. It simultaneously
acts on the two coordinates, preserving their Euclidean separation.
We use only the angular part of the earlier covering argument here. -/
namespace Bolza.Quasi.Mirrors.Broad
open MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

def diskSpin (k : Fin 16) (z : ℂ) : ℂ :=
  spin^[k.val % 8] (if k.val < 8 then z else star z)

theorem norm_iterate_spin (n : ℕ) (z : ℂ) : ‖spin^[n] z‖ = ‖z‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', norm_spin, ih]

theorem norm_diskSpin (k : Fin 16) (z : ℂ) : ‖diskSpin k z‖ = ‖z‖ := by
  rw [diskSpin,norm_iterate_spin]
  split
  · rfl
  · exact norm_star z

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x))
include h

omit [TopologicalSpace X] [T2Space X] in
theorem tail_diskSpin (k : Fin 16) {z : ℂ} (hz : ‖z‖ < 1) :
    f.act (Flag.tail k) (p o z) = p o (diskSpin k z) := by
  have rep (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
      f.act (List.replicate n 1) (p o w) = p o (spin^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,Frame.act,ih,Function.iterate_succ_apply']
      exact h.rot _ (by rw [norm_iterate_spin]; exact hw)
  rw [Flag.tail,Frame.act_append,diskSpin]
  by_cases e : k.val < 8
  · rw [if_pos e,if_pos e]
    exact rep _ hz
  · rw [if_neg e,if_neg e,Frame.act,Frame.act,h.flip _ hz]
    exact rep _ (star_inside hz)

end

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

theorem preserve_sub (k : Fin 16) (v z : ℂ) :
    ‖diskSpin k v - diskSpin k z‖ = ‖v - z‖ := by
  have eq (n : ℕ) (v z : ℂ) : ‖spin^[n] v - spin^[n] z‖ = ‖v-z‖ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        ← show spin (spin^[n] v - spin^[n] z) = spin (spin^[n] v) - spin (spin^[n] z)
          from mul_sub _ _ _,norm_spin,ih]
  rw [diskSpin,diskSpin,eq]
  split
  · rfl
  · rw [← star_sub,norm_star]

#print axioms tail_diskSpin
#print axioms fold
#print axioms preserve_sub
end
end Bolza.Quasi.Mirrors.Broad
