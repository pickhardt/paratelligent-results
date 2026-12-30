import LBNames
/-! # Coxeter edges in the regular tiling

Left multiplication implements changes of frame. Right
multiplication implements passage to the neighboring triangle.
Both maps are involutions, and the orbit of a half-edge has two
members. -/
namespace Klein.Stability.Tiles.Atlas
open Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def step (b : Bool) (w : Wall) (n : ℕ) :=
  if b then (side w).times (rep n) else (rep n).times (side w)

def next (b : Bool) (w : Wall) (n : ℕ) := index (step b w n)

def OK (b : Bool) (w : Wall) (n : ℕ) :=
  next b w n < 336 ∧ rep (next b w n) = step b w n ∧
    next b w (next b w n) = n ∧ next b w n ≠ n ∧
    (rep (next b w n)).sign = !(rep n).sign

instance (b : Bool) (w : Wall) (n : ℕ) : Decidable (OK b w n) := by unfold OK; infer_instance

set_option maxHeartbeats 120000000 in
theorem certified (b : Bool) (w : Wall) (n : Face) : OK b w n := by
  have h : ∀ i : Bool, ∀ j : Wall, ∀ k : Face, OK i j k := by decide +kernel
  exact h b w n

def reflect (b : Bool) (w : Wall) : Equiv.Perm Face where
  toFun n := ⟨next b w n,(certified b w n).1⟩
  invFun n := ⟨next b w n,(certified b w n).1⟩
  left_inv n := Fin.ext (certified b w n).2.2.1
  right_inv n := Fin.ext (certified b w n).2.2.1

theorem reflect_twice (b : Bool) (w : Wall) (n : Face) :
    reflect b w (reflect b w n) = n := Fin.ext (certified b w n).2.2.1

theorem sign (b : Bool) (w : Wall) (n : Face) :
    (rep (reflect b w n)).sign = !(rep n).sign := (certified b w n).2.2.2.2

theorem crossing (b : Bool) (w : Wall) (n : Face) :
    rep (reflect b w n) = step b w n := (certified b w n).2.1

#print axioms crossing

end
end Klein.Stability.Tiles.Atlas

