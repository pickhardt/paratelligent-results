import APathPlane

/-! # Integer potentials on the covering plane
For a fixed oriented cuff, the potential changes by one when crossing
a lift of that cuff. At points on a lift, assign the value on the bank
labelled false. The opposite one-sided trace is one larger. To read
a directed crossing, translate the arriving patch so that its lift
of the boundary point agrees with the lift on the departing patch. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Set Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27000
open Passage
variable {l : ℕ → ℝ} {a : Cycles l} {c : L} {q : Complement a.v id c}

variable {D : CutPlane a} {P : Patches D q}

def offset (i : ℕ) (b : Bool) (j : ℕ) : ℤ := if i = j ∧ b = true then 1 else 0

/-- For each flag, choose a lift of the point of parameter zero on
the corresponding boundary of the lifted piece. No choice of a path
between the lifts, or between pieces, is part of these data. -/
structure Potentials (P : Patches D q) where
  H : ℕ → Space → ℤ
  action : ∀ j ∈ c, ∀ γ p, upper p → upper (a.act D.x γ p) →
    H j (a.act D.x γ p) = H j p + intersection (D.homology γ) (a.v j)
  locally : ∀ j ∈ c, ∀ n < q.cells.length, ContinuousOn (H j) (P.zone n)
  lift : ℕ → Bool → Space
  bank : ∀ i ∈ c, ∀ b, lift i b ∈ closure (P.zone (banks q i b))
  point : ∀ i ∈ c, ∀ b, a.proj D.x (lift i b) = a.path i 0
  trace : ∀ i ∈ c, ∀ b, ∀ j ∈ c,
    Tendsto (H j) (nhdsWithin (lift i b) (P.zone (banks q i b))) (nhds (H j (lift i b) + offset i b j))

namespace Potentials
variable (p : Potentials P)

def level (n j : ℕ) : ℤ :=
  if h : n < q.cells.length then p.H j (P.connected n h).nonempty.choose else 0

theorem value {i j : ℕ} (hi : i ∈ c) (b : Bool) (hj : j ∈ c) :
    p.H j (p.lift i b) = p.level (banks q i b) j - offset i b j := by
  have hn := bank_valid q hi b
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (p.bank i hi b)
  rw [eq_sub_iff_add_eq]
  refine tendsto_nhds_unique_of_eventuallyEq (p.trace i hi b j hj) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold level
  rw [dif_pos hn]
  exact (P.connected _ hn).isPreconnected.constant (p.locally _ hj _ hn)
    hx (P.connected _ hn).nonempty.choose_spec

include p in
theorem edge {f : Flag} (h : f.1 ∈ c) :
    ∃ z, ∀ j ∈ c, intersection z (a.v j) = Passage.count j f +
      p.level (banks q f.1 f.2) j - p.level (banks q f.1 (!f.2)) j := by
  obtain ⟨i,b⟩ := f
  change i ∈ c at h
  have sheet (e : Bool) : upper (p.lift i e) :=
    P.sheet _ (bank_valid q h e) (p.bank _ h e)
  obtain ⟨γ,e⟩ := a.orbit D.x _ _ (sheet (!b)) (sheet b)
    ((p.point i h (!b)).trans (p.point i h b).symm)
  refine ⟨D.homology γ,fun j hj => ?_⟩
  have z := p.action j hj γ _ (sheet (!b)) (e.symm ▸ sheet b)
  rw [e,p.value h b hj,p.value h (!b) hj] at z
  cases b <;> by_cases w : i = j <;>
    simp only [Passage.count,Passage.turn,offset,w,if_true,if_false,and_true,and_false,
      Bool.false_eq_true,Bool.not_false,Bool.not_true] at z ⊢ <;> omega

#print axioms value
#print axioms edge
end Potentials
end
end Klein.Primitive.Lifted
