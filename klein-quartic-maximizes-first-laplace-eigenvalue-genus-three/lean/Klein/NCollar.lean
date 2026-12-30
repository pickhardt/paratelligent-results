import NLoop
import APlaneCut

/-! # Labels from the closed pieces of a cut
The pieces cover the surface and meet only along cuffs, so a point off the
cuffs lies in one piece. The number of that piece is locally constant. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Filter Topology Pf Pf.Homology Short
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {J : Frames a} {c : Mark.L}

section Label
variable (T : TopologyOn a) {q : Complement C.v id c} (P : Patches T.plane q)

open Classical in
/-- The number of the piece containing a point. -/
def pieceOf (y : C.Point) : ℕ := (P.cover y).choose

theorem pieceOf_lt (y : C.Point) : pieceOf T P y < q.cells.length := (P.cover y).choose_spec.1
theorem pieceOf_mem (y : C.Point) : y ∈ P.cell (pieceOf T P y) := (P.cover y).choose_spec.2

theorem pieceOf_eq {y : C.Point} (hy : y ∈ away C id c) {n : ℕ} (hn : n < q.cells.length)
    (h : y ∈ P.cell n) : pieceOf T P y = n := by
  by_contra ne
  obtain ⟨i,hi,_,_,_,t,e⟩ := P.overlap _ (pieceOf_lt T P y) n hn ne y (pieceOf_mem T P y) h
  exact hy i hi t e

/-- The quotient topology is at least as fine as the given one. -/
theorem finer : quotient a ≤ T.space := by
  letI := T.space
  have h : Continuous (down a) := T.continuous.comp_continuous continuous_subtype_val (fun v => v.2)
  exact continuous_iff_coinduced_le.mp h

theorem piece_locally {y : C.Point} (hy : y ∈ away C id c) :
    letI := quotient a
    ∃ U : Set C.Point, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, z ∈ away C id c →
      pieceOf T P z = pieceOf T P y := by
  letI := T.space
  let I := {m | m < q.cells.length ∧ m ≠ pieceOf T P y}
  have fin : I.Finite := (Set.finite_Iio q.cells.length).subset fun m h => h.1
  have cl : IsClosed (⋃ m ∈ I, P.cell m) := fin.isClosed_biUnion fun m h => P.closed m h.1
  refine ⟨(⋃ m ∈ I, P.cell m)ᶜ,finer T _ cl.isOpen_compl,?_,?_⟩
  · simp only [Set.mem_compl_iff,Set.mem_iUnion,not_exists]
    intro m h k
    exact h.2 (pieceOf_eq T P hy h.1 k).symm
  · intro z hz _
    by_contra ne
    exact hz (Set.mem_iUnion₂.mpr ⟨_,⟨pieceOf_lt T P z,ne⟩,pieceOf_mem T P z⟩)

theorem piece_continuous :
    letI := quotient a
    letI : TopologicalSpace ℕ := ⊥
    ContinuousOn (pieceOf T P) (away C id c) := by
  letI := quotient a
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := discreteTopology_bot _
  intro y hy
  obtain ⟨U,oU,yU,h⟩ := piece_locally T P hy
  have e : ∀ᶠ z in 𝓝[away C id c] y, pieceOf T P z = pieceOf T P y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (oU.mem_nhds yU),self_mem_nhdsWithin] with z u v
      using h z u v
  exact (tendsto_congr' e).mpr tendsto_const_nhds
end Label

/-- Two lines at least 1.22 apart: a point of one is off a collar of the other. -/
theorem off_collar {n k v : Sp} (nn : lo n n = -1) (kk : lo k k = -1) (vv : lo v v = 1)
    (kv : lo k v = 0) (far : 1.22 ≤ |lo n k|) : 0.6 < |lo n v| := by
  have g : lo n k^2 ≤ 1+lo n v^2 := by
    have h := vol_mul n k v n k v
    rw [nn,kk,vv,kv,lo_comm k n,lo_comm v n,lo_comm v k,kv] at h
    nlinarith only [h,mul_self_nonneg (vol n k v)]
  by_contra h
  rw [not_lt] at h
  have s := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1.22) far
  have t := mul_self_le_mul_self (abs_nonneg (lo n v)) h
  rw [abs_mul_abs_self] at s t
  norm_num at s t
  nlinarith only [g,s,t]

/-- The collar of a lifted cuff meets no other lifted cuff. -/
theorem collar_away (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l i < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path i r = C.path j s → i = j)
    {i : ℕ} (hi : i ∈ c) {g : D.Γ} (A : Axis J g i) {v : Sky}
    (ne : lo A.N v.val ≠ 0) (near : |lo A.N v.val| ≤ 0.6) : down a v ∈ away C id c := by
  intro j hj s hs
  obtain ⟨f,hf⟩ := orbit J (u := line a j s) (v := v) (by rw [down_line]; exact hs.symm)
  obtain ⟨B⟩ := axis J f j
  have bv : lo B.N v.val = 0 := by rw [←hf]; exact B.on s
  have miss : ∀ x y, move J g (line a i x) ≠ move J f (line a j y) := by
    intro x y hit
    have ij : i = j := by
      have := congrArg (down a) hit
      rw [down_move,down_move,down_line,down_line] at this
      exact apart i hi j hj _ _ this
    subst ij
    obtain ⟨y',hy⟩ := one_curve sys (short _ hi) hit.symm s
    exact ne (by rw [←hf,hy]; exact A.on y')
  exact absurd near (not_le.mpr (off_collar A.unit B.unit (unit_sky v) bv
    (spread sys (short _ hi) (short _ hj) A B miss)))

#print axioms piece_continuous
#print axioms collar_away
end
end Klein.Pants.Weave.Paving.Joint
