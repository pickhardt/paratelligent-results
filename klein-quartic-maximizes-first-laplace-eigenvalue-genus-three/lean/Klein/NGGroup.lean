import NGRegular
/-! The two order-eight classes are distinguished by the ratio
of squared trace to determinant. This ratio is unchanged by
projective normalization and by conjugating the inverse. -/
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

open ComplexColumn
open Klein.Column (group)
open Tiles

open Mat

theorem marked_iff (i : G) : cls i = 7 ↔ (rep i).marked := by
  have e : (rep i).marked ↔ ((item i).a+(item i).d)^2 % 7 = (6*(item i).det)%7 := by
    obtain ⟨_,b,c,_,_⟩ := listed _ (named i)
    have d := determinant _ b c
    unfold marked
    rw [← (ZMod.val_injective 7).eq_iff]
    change (((((item i).a:F)+(item i).d)^2).val = (6*(mat (item i)).det).val) ↔ _
    rw [← Nat.cast_add,← Nat.cast_pow,ZMod.val_natCast,ZMod.val_mul,d]
    rfl
  rw [e,← labelled,label]
  generalize item i = x
  split
  · subst x;decide +kernel
  · split
    · exact iff_of_true rfl (by assumption)
    · rename_i h
      apply iff_of_false _ h
      split <;> first | decide | split <;> decide

theorem conjugate_trace (a b : Mat) :
    (a.adj.mul (b.adj.mul a)).tr = a.det*b.tr := by
  simp only [tr,mul,adj,det];ring

theorem conjugate_marked (a b : Mat) (s t : F) (u : a.good) (hs : s ≠ 0) (ht : t ≠ 0) :
    (scaled s (a.adj.mul (scaled t (b.adj.mul a)))).marked ↔ b.marked := by
  rw [mul_scaled,scaled_scaled,marked,tr_scaled,conjugate_trace,det_scaled,det_mul,
    det_mul,det_adj,det_adj,marked]
  let k := s*t*a.det
  have kn : k ≠ 0 := nz_mul _ _ (nz_mul s t hs ht) u
  rw [show (s*t*(a.det*b.tr))^2 = (k*k) * b.tr^2 by unfold k;ring,
    show 6*((s*t)^2 * (a.det*(b.det*a.det))) = (k*k) * (6*b.det) by unfold k;ring]
  exact ⟨undo (nz_mul _ _ kn kn),congrArg (fun z => k*k*z)⟩

theorem right_cancel {i j k : G} (p : (item i).times (item k) = (item j).times (item k)) :
    i = j := by
  have law (n : G) : (item n).times (item 0) = item n := by
    simpa only [unit] using times_relative n n
  have e := congrArg (fun m => Column.G.times m (item (relative k 0))) p
  dsimp only at e
  rw [times_assoc _ _ _ (named _) (named _) (named _),
    times_assoc _ _ _ (named _) (named _) (named _),times_relative,law,law] at e
  exact item_inj e

theorem column (g : G) : Function.Bijective (fun h => relative h g) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  change relative i g = relative j g at h
  apply right_cancel (k:=relative i g)
  rw [times_relative,h,times_relative]

theorem preserves (g h : G) :
    cls (relative g (relative h g)) = 7 ↔ cls h = 7 := by
  rw [marked_iff,marked_iff,rep_relative,divide,fixed]
  have h₁ := nz_inv (pivot_nz (mul_good (adj_good (good g)) (good (relative h g))))
  have h₂ := nz_inv (pivot_nz (mul_good (adj_good (good h)) (good g)))
  rw [rep_relative,divide,fixed] at h₁ ⊢
  exact conjugate_marked _ _ _ _ (good g) h₁ h₂

theorem conjugacy : Conjugacy (table relative unit) where
  unit := start
  perm g := (relative g).bijective.comp (column g)
  preserve := preserves

#print axioms conjugacy

end
end Klein.Stability.Symmetry.Projective

