import JGRead

/-! # The same integer offsets for both homology and lengths -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Double c} {x : Point} {z : ℤ}
namespace Cut
variable (b : Cut d a g q rank x z) (n : Primitive.Named g c q) (m : Match a g c q rank)
  {L : ℝ} {p : Point}

include n m in
theorem route {t i : ℕ} (ht : t ∈ g) (tc : t ∉ c) (hi : i < 15)
    (e : which i = which (idOf c t)) (r : Lift) (ok : Allowed i r)
    (u : ∀ j < count i, r j = offset c t (here c i j)) :
    readIndex b.periods.index i (wind c t i (orientedTurns (fun _ => 1) b.shift) r) = rank t := by
  have v : Legal c (which i) (b.actual t) := by
    rw [e]
    exact (valid _).slide _ _
  refine (b.periods.identify n hi v ?_ (wind_allowed ok)).trans ?_
  · intro j hj
    have w := (visited (r:=r) n hi hj).1
    unfold actual slide wind orientedTurns
    rw [u j hj,if_pos w,one_mul]
    rfl
  · rw [e,b.root n m ht tc]

def development (n : Primitive.Named g c q) (m : Match a g c q rank) (base : Regular L p) :
    Development L p x l g c q rank b.shift base where
  ε := fun _ => 1
  signs _ _ := Or.inl rfl
  idx := b.periods.index
  placement := m.placement.nodup_iff.mpr List.nodup_range
  holonomy := b.periods.holonomy n
  lengths := b.boundaries
  quad t ht i h fit := by
    have k := (verify n).2.2.2.2.1 t ht i h fit
    have j := (verify n).2.2.2.1 t ht
    have a' : (fun s => 2*base.extra i.val (s%4)) = code i.val := by
      funext s
      rw [code,if_neg (not_lt.mpr h),base.zero _ h i.isLt _ (by omega),mul_zero]
    rw [a']
    refine b.route n m ((layoutFacts m.layout).2.2.2.1 ht) j.1 i.isLt (by rw [k])
      _ (code_allowed _) ?_
    intro s _
    simp [offset,k,code,not_lt.mpr h]
  triangle t ht a fit := by
    obtain ⟨tc,u,v⟩ := (verify n).2.2.2.2.2.1 t ht
    let k : Fin 3 := ⟨idOf c t%3,by omega⟩
    have hi : 3*a.val < 12 := by omega
    have e : which (3*a.val) = which (idOf c t) := by
      rw [which,if_pos hi,which,if_pos u,(v a fit).1]
      omega
    have f := feet n a k
    exact ⟨key k.val,f,regular_key base _ hi k,b.route n m (List.mem_filter.mp ht).1 tc
      (by omega) e _ (f.allowed n) (fun j hj => (canonical n t ht fit j
        (by simpa only [count,if_pos hi] using hj)).symm)⟩

#print axioms development
end Cut
end Weave
end
end Klein.Pants
