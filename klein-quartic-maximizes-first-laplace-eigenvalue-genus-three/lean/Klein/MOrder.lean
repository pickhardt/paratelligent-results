import MClock
import MSucc

/-! On a directed period, the earliest labelled crossing is the
origin. Read the preceding crossing by maximizing over earlier
times, using the full period at the origin. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

def Before (w : Mark.L) (f : ℕ → ℝ) (p k : ℕ) : Prop :=
  if k = w.headD 0 then f k < f p ∧ ∀ u ∈ w, f u ≤ f p
  else f p < f k ∧ ∀ u ∈ w, f u < f k → f u ≤ f p

theorem previous_exists {w : Mark.L} {f : ℕ → ℝ} {k : ℕ}
    (hk : k ∈ w) (hr : ∃ r ∈ w, r ≠ k)
    (head : f (w.headD 0) = 0) (pos : ∀ i ∈ w, 0 ≤ f i)
    (inj : Set.InjOn f {p | p ∈ w}) : ∃ p ∈ w, Before w f p k := by
  classical
  have hm : w.headD 0 ∈ w := by
    cases w with
    | nil => simp at hk
    | cons => simp
  by_cases b : k = w.headD 0
  · obtain ⟨r,wr,ne⟩ := hr
    have h : f k < f r := by
      have diff : f k ≠ f r := fun e => ne (inj hk wr e).symm
      exact lt_of_le_of_ne (by rw [b,head]; exact pos r wr) diff
    obtain ⟨p,hp,t⟩ := Finset.exists_max_image w.toFinset f ⟨k,List.mem_toFinset.mpr hk⟩
    exact ⟨p,List.mem_toFinset.mp hp,by
      rw [Before,if_pos b]
      exact ⟨h.trans_le (t r (List.mem_toFinset.mpr wr)),fun u hu => t u (List.mem_toFinset.mpr hu)⟩⟩
  · let s := w.toFinset.filter (fun p => f p < f k)
    have h : f (w.headD 0) < f k :=
      lt_of_le_of_ne (by rw [head]; exact pos k hk) (fun e => b (inj hm hk e).symm)
    have mem (i) : i ∈ s ↔ i ∈ w ∧ f i < f k := by simp [s]
    obtain ⟨p,hp,t⟩ := Finset.exists_max_image s f ⟨_,(mem _).mpr ⟨hm,h⟩⟩
    obtain ⟨wp,lt⟩ := (mem p).mp hp
    exact ⟨p,wp,by
      rw [Before,if_neg b]
      exact ⟨lt,fun u hu d => t u ((mem u).mpr ⟨hu,d⟩)⟩⟩

theorem Before.unique {w : Mark.L} {f : ℕ → ℝ} {k p r : ℕ}
    (inj : Set.InjOn f {i | i ∈ w}) (hp : p ∈ w) (hr : r ∈ w)
    (u : Before w f p k) (v : Before w f r k) : p = r := by
  apply inj hp hr
  unfold Before at u v
  split at u <;> rename_i h
  · rw [if_pos h] at v
    exact le_antisymm (v.2 p hp) (u.2 r hr)
  · rw [if_neg h] at v
    exact le_antisymm (v.2 p hp u.1) (u.2 r hr v.1)

#print axioms previous_exists
end Joint
end
end Klein.Pants.Weave.Paving
