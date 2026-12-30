import NGCanonical
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

open ComplexColumn
open Klein.Column (group)
open Tiles

open Mat

theorem admissible {u : Mat} (a : u.good) (h : u.canonical) : raw u ∈ group := by
  apply List.mem_filter.mpr
  constructor
  · simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
    rcases h with k|⟨k,l⟩
    · left
      exact ⟨u.b.val,u.b.val_lt,u.c.val,u.c.val_lt,u.d.val,u.d.val_lt,by simp [raw,k];rfl⟩
    · right
      exact ⟨u.c.val,u.c.val_lt,u.d.val,u.d.val_lt,by simp [raw,k,l];rfl⟩
  · have p := determinant (raw u) u.b.val_lt u.c.val_lt
    rw [raw_mat] at p
    rw [← p];simp [ZMod.val_eq_zero,a,show u.det ≠ 0 from a]

theorem link (u v : Column.G) :
    u.times v = raw ((mat u).mul (mat v)).fixed := by
  have law (x y z w : ℕ) : ((x:F) * y + z*w).val = (x*y+z*w)%7 := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast]
  have total (x : F) : (finv x).val = Column.inv x.val := by
    have k : ∀ i : Fin 7, Column.inv i.val < 7 := by decide +kernel
    exact ZMod.val_natCast_of_lt (k ⟨x.val,x.val_lt⟩)
  have f (x y : F) : (if x = 0 then y else x).val = if x.val = 0 then y.val else x.val := by
    simp only [ZMod.val_eq_zero]; split <;> rfl
  simp only [Column.G.times,raw,fixed,pivot,scaled,mat,Mat.mul,ZMod.val_mul,total,f,law]
  simp only [Nat.mul_comm]

theorem mat_good (u : Column.G) (hu : u ∈ group) : (mat u).good := by
  have e : rep ⟨_,(Atlas.decode _ hu).1⟩ = mat u := by
    rw [rep,enumeration];exact congrArg mat (Atlas.decode _ hu).2
  rw [← e]
  exact good _

theorem times_mem (a b : Column.G) (ha : a ∈ group) (hb : b ∈ group) :
    a.times b ∈ group := by
  rw [link]
  have d := mul_good (mat_good _ ha) (mat_good _ hb)
  exact admissible (fixed_good d) (normalized d)

theorem times_assoc (a b c : Column.G) (ha : a ∈ group) (hb : b ∈ group) (hc : c ∈ group) :
    (a.times b).times c = a.times (b.times c) := by
  simp only [link,raw_mat,compose (mat_good _ ha) (mat_good _ hb) (mat_good _ hc)]
#print axioms times_assoc

end
end Klein.Stability.Symmetry.Projective

