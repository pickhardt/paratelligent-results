import LGAdapt
import LGShear

/-! # From seven geometric circuits to all lifted classes

Only the untwisted tour for each of the seven circuits needs to be
marked under reflection. For all other words the action follows by
taking their explicit peripheral powers. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}

namespace Tours
variable (s : Tours d c rank) (n : Primitive.Named g c q) (m : Match a g c q rank)

structure Reflection (s : Tours d c rank) where
  action : Coordinates →+ Coordinates
  anti : ∀ u v, form (action u) (action v) = -form u v
  cuffs : ∀ p ∈ c, action (s.side p) = -s.side p
  base_tours : ∀ j < 7, action (d.ab (s.initial j)) =
    d.ab (s.word j (fun _ => -(base j)))

namespace Reflection
variable {s} (f : s.Reflection)

theorem reflect_sum (j : ℕ) (r : Lift) (ok : Legal c j r)
    (w : Mark.L) (h : w ⊆ c) :
    s.sum j (spin j (-r)) w =
      s.sum j (spin j (fun _ => -base j)) w + f.action (s.sum j (spin j r) w) := by
  induction w with
  | nil => simp [sum]
  | cons p w ih =>
    have e (v : Lift) : s.sum j v (p::w) = (v p * flow c j p) • s.side p + s.sum j v w := by
      simp [sum]
    obtain ⟨hp,hw⟩ := List.cons_subset.mp h
    have t : spin j (fun _ => -base j) p = -base j := by simp only [spin];omega
    rw [e,e,e,map_add,map_zsmul,f.cuffs _ hp,ih hw,Strip.reverse ok p hp,t,sub_mul,
      sub_smul,smul_neg]
    abel

include n in
theorem reflect_word (j : ℕ) (hj : j < 7) (r : Lift) (ok : Legal c j r) :
    f.action (d.ab (s.word j r)) = d.ab (s.word j (-r)) := by
  rw [s.read_word,map_sub,f.base_tours j hj,s.read_word,s.read_word,
    f.reflect_sum _ _ ok _ ((Strip.check n).1 ⟨j,hj⟩).2.1,sub_add_eq_sub_sub]

def double (n : Primitive.Named g c q) (m : Match a g c q rank) : Double c where
  cuff := s.side
  loop j r := d.ab (s.word j r)
  disjoint _ hp _ ht := s.disjoint m hp ht
  read j hj r _ := s.read n m j hj r
  same j hj r v e := congrArg d.ab
    (s.support j r v fun p hp => e p (((Strip.check n).1 ⟨j,hj⟩).2.1 hp))
  deck j hj r _ := s.change n j hj r
  mirror := f.action
  anti := f.anti
  reverse := f.reflect_word n

def related (n : Primitive.Named g c q) (m : Match a g c q rank) := Star.adapt (f.double n m) n

include n m in
theorem coordinate (j : ℕ) (hj : j < 7) (r : Lift) (ok : Legal c j r) :
    (Integral.witness n).loop j r = d.laps (s.word j r) •
      (f.related n m).change (a.v (d.root (s.word j r))) := by
  have e := Star.on_loop (f.double n m) n j hj r ok
  change (f.related n m).change (d.ab (s.word j r)) = _ at e
  rw [d.decomposition,map_zsmul] at e
  exact e.symm

include n m in
theorem cuff (p : ℕ) (hp : p ∈ c) :
    ∃ e : ℤ, Mark.Sign e ∧ (f.related n m).change (a.v (rank p)) = e • (Integral.witness n).cuff p := by
  have h := s.sign p hp
  have e : s.direction p * s.direction p = 1 := by
    rcases h with v|v <;> rw [v] <;> decide
  refine ⟨_,h,?_⟩
  rw [← Star.on_cuff (f.double n m) n p hp]
  change _ = s.direction p • (f.related n m).change (s.direction p • a.v (rank p))
  rw [map_zsmul,smul_smul,e,one_smul]

#print axioms coordinate
end Reflection

end Tours
end
end Klein.Pants.Weave

