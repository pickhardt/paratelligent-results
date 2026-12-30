import NGTransport
import LBStep
/-! The regular action is the left multiplication action
of the exact matrices used for the column transports. -/
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

open ComplexColumn
open Klein.Column (group)
open Tiles

open Mat

def divide (i j : G) : Mat := ((rep i).adj.mul (rep j)).fixed

theorem divide_mem (i j : G) : raw (divide i j) ∈ group := by
  have h := mul_good (adj_good (good i)) (good j)
  exact admissible (fixed_good h) (normalized h)

def rel (i j : G) : G := ⟨_,(Atlas.decode _ (divide_mem i j)).1⟩

theorem rep_rel (i j : G) : rep (rel i j) = divide i j := by
  rw [rep,enumeration]
  exact (congrArg mat (Atlas.decode _ (divide_mem i j)).2).trans (raw_mat _)

theorem act (i j : G) : (item i).times (item (rel i j)) = item j := by
  rw [link]
  change raw ((rep i).mul (rep (rel i j))).fixed = item j
  rw [rep_rel]
  have e := mul_good (adj_good (good i)) (good j)
  rw [divide,fixed.eq_def ((rep i).adj.mul (rep j)),mul_scaled,cancel,scaled_scaled]
  have k := nz_mul _ _ (nz_inv (pivot_nz e)) (good i)
  rw [fixed_unique (scaled_good (good j) k) (canonical j) k rfl,raw_rep]

theorem bij (i : G) : Function.Bijective (rel i) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  exact item_inj (by rw [← act i x,h,act])

def relative (i : G) : Equiv.Perm G := Equiv.ofBijective _ (bij i)
theorem times_relative (i j : G) : (item i).times (item (relative i j)) = item j := act _ _

theorem rep_relative (i j : G) : rep (relative i j) = divide i j := rep_rel _ _

theorem unit (i : G) : relative i i = 0 := by
  apply rep_inj
  rw [rep_relative,divide,adj_mul,rep_zero]
  have k : Mat.id.good := by rw [← rep_zero];exact good 0
  have s : Mat.id.canonical := by rw [← rep_zero];exact canonical 0
  exact fixed_unique (scaled_good k (good i)) s (good i) rfl

theorem start (i : G) : relative 0 i = i := by
  apply rep_inj
  rw [rep_relative,divide,rep_zero,adj_id,id_mul]
  exact fixed_unique (good i) (canonical i) (t:=1) (by decide) (scaled_one _).symm

theorem solve {i j k : G} (p : (item i).times (item k) = item j) : relative i j = k := by
  obtain ⟨y,rfl⟩ := (relative i).surjective k
  rw [times_relative] at p
  rw [item_inj p]

theorem left_wall (g h : G) (w : Atlas.Wall) :
    relative (Atlas.reflect true w g) (Atlas.reflect true w h) = relative g h := by
  have eq (i : G) : item (Atlas.reflect true w i) = (Column.side w).times (item i) := by
    rw [enumeration,enumeration,Atlas.crossing];rfl
  apply solve
  rw [eq,eq,times_assoc _ _ _ (Atlas.wall w) (named _) (named _),times_relative]

#print axioms left_wall

end
end Klein.Stability.Symmetry.Projective

