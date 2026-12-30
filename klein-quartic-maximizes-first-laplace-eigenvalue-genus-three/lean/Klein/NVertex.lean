import NCut

/-! # The pieces of the cut are the vertices of the reference graph -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Short Primitive Primitive.Lifted Strip Hexagonal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {g c q : Mark.L} {rank : ℕ → ℕ}

def vertexCuffs (c : Mark.L) (v : Fin 4) : List ℕ :=
  c.filter ((List.finRange 3).map fun k => name c (edgeAt v k).val).contains

theorem vertex_stars (n : Primitive.Named g c q) :
    ((List.finRange 4).map (vertexCuffs c)).Perm (stars g c q) := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

def Ends (c : Mark.L) : Prop := ∀ j : Fin 7, ∀ p ∈ slots c j,
  (∀ r ∈ slots c j, p ≠ r → (Rim.sink c j p).1 ≠ (Rim.sink c j r).1 ∧
    (Rim.source c j p).1 ≠ (Rim.source c j r).1) ∧
  (Rim.source c j p).1 ≠ (Rim.sink c j p).1 ∧
  ∀ v : Fin 4, p ∈ vertexCuffs c v ↔ v = (Rim.source c j p).1 ∨ v = (Rim.sink c j p).1
instance (c : Mark.L) : Decidable (Ends c) := by unfold Ends; infer_instance

theorem ends (n : Primitive.Named g c q) : Ends c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem force (n : Primitive.Named g c q) : ForcedPants g c q := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact forced valid0
  · exact forced valid1
  · exact forced valid2

open Classical in
/-- Read a rank back as the name of a cuff. -/
def unrank (c : Mark.L) (rank : ℕ → ℕ) (x : ℕ) : ℕ :=
  if h : ∃ p ∈ c, rank p = x then h.choose else 0

theorem unrank_rank (inj : ∀ p ∈ c, ∀ r ∈ c, rank p = rank r → p = r) {p : ℕ} (hp : p ∈ c) :
    unrank c rank (rank p) = p := by
  have h : ∃ r ∈ c, rank r = rank p := ⟨p,hp,rfl⟩
  rw [unrank,dif_pos h]
  exact inj _ h.choose_spec.1 _ hp h.choose_spec.2

section Pull
variable {v : ℕ → Coordinates} (Q : Complement v id (c.map rank))

theorem flag_rank {r : Region} (hr : r ∈ Q.cells) {f : Flag} (hf : f ∈ r.flags) :
    ∃ p ∈ c, rank p = f.1 := by
  have h : f ∈ (Q.cells.map Region.flags).flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hr,hf⟩
  have h' := Q.copies.mem_iff.mp h
  simp only [List.mem_append,List.mem_map] at h'
  rcases h' with ⟨i,⟨p,hp,e⟩,rfl⟩|⟨i,⟨p,hp,e⟩,rfl⟩ <;> exact ⟨p,hp,e⟩

def rowOf (c : Mark.L) (rank : ℕ → ℕ) (r : Region) : Primitive.Piece :=
  ⟨r.genus,r.flags.map fun f => unrank c rank f.1⟩

def pull (inj : ∀ p ∈ c, ∀ r ∈ c, rank p = rank r → p = r) : Pieces v rank c where
  rows := Q.cells.map (rowOf c rank)
  stable p h := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    simpa [rowOf,Region.piece] using r.stable
  circles := by
    have h := Q.copies.map (fun f => unrank c rank f.1)
    have e : (c.map rank).map (unrank c rank) = c := by
      rw [List.map_map]
      conv_rhs => rw [←List.map_id c]
      exact List.map_congr_left fun p hp => unrank_rank inj hp
    simp only [List.map_append,List.map_map,Function.comp_def,List.map_flatten] at h e ⊢
    rw [e] at h
    exact h
  euler := by
    have h := Q.pieces.euler
    simpa [Complement.pieces,rowOf,Region.piece,Piece.info,Function.comp_def] using h
  pairing p h t := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have k := Q.pieces.pairing r.piece (List.mem_map_of_mem hr) t
    have e : (rowOf c rank r).cuffs.map (fun i => intersection (v t) (v (rank i))) =
        r.piece.cuffs.map (fun i => intersection (v t) (v (id i))) := by
      simp only [rowOf,Region.piece,List.map_map]
      refine List.map_congr_left fun f hf => ?_
      obtain ⟨p,hp,e⟩ := flag_rank Q hr hf
      simp only [Function.comp,id,←e,unrank_rank inj hp]
    rw [e]; exact k
end Pull


section Cells
variable (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

include m in
omit n in
theorem crossed (t : ℕ) (ht : t ∈ g) (i : ℕ) (hi : i ∈ c) : cross t i =
    Pf.Homology.parity (intersection (C.v (rank t)) (C.v (rank i))) := by
  have e := m.meets t ht i ((layoutFacts m.layout).2.2.1 hi)
  have le : C.surface.meet (rank t) (rank i) ≤ 1 := by rw [e]; split <;> decide
  have h : (intersection (C.v (rank t)) (C.v (rank i))).natAbs = if cross t i then 1 else 0 :=
    (C.surface.absolute le).trans e
  unfold Pf.Homology.parity
  cases k : cross t i <;> simp only [k,if_true,if_false,Bool.false_eq_true] at h
  · have : intersection (C.v (rank t)) (C.v (rank i)) = 0 := Int.natAbs_eq_zero.mp h
    simp [this]
  · rcases Int.natAbs_eq_iff.mp h with h|h <;> simp [h]

include n m in
/-- Every piece is one vertex: the two banks of a cuff are its two ends,
and each bank piece also touches another cuff. -/
theorem cell_vertex (Q : Complement C.v id (c.map rank)) :
    (∀ p ∈ c, banks Q (rank p) true ≠ banks Q (rank p) false ∧
      ∀ b, ∃ r ∈ c, r ≠ p ∧ ∃ d, banks Q (rank r) d = banks Q (rank p) b) ∧
    ∃ V : ℕ → Fin 4, ∀ p ∈ c, V (banks Q (rank p) true) ≠ V (banks Q (rank p) false) ∧
      ∀ b, p ∈ vertexCuffs c (V (banks Q (rank p) b)) := by
  obtain ⟨len,nd,sub,_,_,_⟩ := layoutFacts m.layout
  have inj : ∀ p ∈ c, ∀ r ∈ c, rank p = rank r → p = r :=
    fun p hp r hr e => m.inject (sub hp) (sub hr) e
  let W := pull (rank := rank) Q inj
  have tet := (W.tetrahedral len (force n) (crossed m) nd).trans (vertex_stars n).symm
  have rowNodup {r : Region} (hr : r ∈ Q.cells) :
      (r.flags.map fun f => unrank c rank f.1).Nodup ∧ r.flags.length = 3 := by
    have h : rowOf c rank r ∈ W.rows := List.mem_map_of_mem hr
    refine ⟨(W.localRow len (force n) (crossed m) h).1,?_⟩
    have := ((W.pants len).2 _ h).2
    simpa [rowOf] using this
  have cnd : (c.map rank).Nodup := nd.map_on fun p hp r hr e => inj p hp r hr e
  have flat : ((Q.cells.map Region.flags).flatten).Nodup := by
    refine Q.copies.nodup_iff.mpr (List.nodup_append.mpr ⟨?_,?_,?_⟩)
    · exact cnd.map fun x y e => (Prod.mk.inj e).1
    · exact cnd.map fun x y e => (Prod.mk.inj e).1
    · intro x hx hy
      obtain ⟨_,_,e₁⟩ := List.mem_map.mp hx
      obtain ⟨_,_,e₂⟩ := List.mem_map.mp hy
      rw [←e₁] at e₂; simp at e₂
  have bk {p : ℕ} (hp : p ∈ c) (b : Bool) : ∃ h : banks Q (rank p) b < Q.cells.length,
      (rank p,b) ∈ (Q.cells[banks Q (rank p) b]).flags := by
    have h := bank_valid Q (List.mem_map_of_mem hp) b
    exact ⟨h,of_decide_eq_true (List.findIdx_getElem (w := h))⟩
  have one {i j : ℕ} (hi : i < Q.cells.length) (hj : j < Q.cells.length) {f : Flag}
      (fi : f ∈ (Q.cells[i]).flags) (fj : f ∈ (Q.cells[j]).flags) : i = j := by
    have pw := (List.pairwise_map.mp (List.nodup_flatten.mp flat).2)
    have pw' := List.pairwise_iff_getElem.mp pw
    rcases lt_trichotomy i j with h|h|h
    · exact absurd fj (pw' i j hi hj h fi)
    · exact h
    · exact absurd fi (pw' j i hj hi h fj)
  have ne {p : ℕ} (hp : p ∈ c) : banks Q (rank p) true ≠ banks Q (rank p) false := by
    intro e
    obtain ⟨h₁,f₁⟩ := bk hp true
    obtain ⟨h₂,f₂⟩ := bk hp false
    have f₂' : (rank p,false) ∈ (Q.cells[banks Q (rank p) true]).flags := by
      simpa only [e] using f₂
    have := List.inj_on_of_nodup_map (rowNodup (List.getElem_mem h₁)).1 f₁ f₂' rfl
    simp at this
  refine ⟨fun p hp => ⟨ne hp,fun b => ?_⟩,?_⟩
  · obtain ⟨h,f⟩ := bk hp b
    obtain ⟨row,three⟩ := rowNodup (List.getElem_mem h)
    set R := Q.cells[banks Q (rank p) b]
    have : ∃ f' ∈ R.flags, f' ≠ (rank p,b) := by
      by_contra! same
      have two : R.flags.Nodup := row.of_map _
      have sub : R.flags ⊆ [(rank p,b)] := fun x hx => by simp [same x hx]
      have := (two.subperm sub).length_le
      rw [three] at this; simp at this
    obtain ⟨⟨i,d⟩,mem,diff⟩ := this
    obtain ⟨r,hr,e⟩ := flag_rank Q (List.getElem_mem h) mem
    change rank r = i at e
    subst e
    refine ⟨r,hr,?_,d,?_⟩
    · rintro rfl
      exact diff (List.inj_on_of_nodup_map row mem f rfl)
    · obtain ⟨h',f'⟩ := bk hr d
      exact one h' h f' mem
  · let L := Q.cells.map fun r => Pieces.order c (rowOf c rank r)
    have eL : W.rows.map (Pieces.order c) = L := by
      change (Q.cells.map (rowOf c rank)).map _ = _
      rw [List.map_map]; rfl
    rw [eL] at tet
    have vn : ((List.finRange 4).map (vertexCuffs c)).Nodup := by
      rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
    have Ln : L.Nodup := tet.nodup_iff.mpr vn
    have ex (i : ℕ) : ∃ v : Fin 4, ∀ h : i < Q.cells.length,
        vertexCuffs c v = Pieces.order c (rowOf c rank Q.cells[i]) := by
      by_cases h : i < Q.cells.length
      · have : Pieces.order c (rowOf c rank Q.cells[i]) ∈ L :=
          List.mem_map_of_mem (f := fun r => Pieces.order c (rowOf c rank r)) (List.getElem_mem h)
        obtain ⟨v,_,e⟩ := List.mem_map.mp (tet.mem_iff.mp this)
        exact ⟨v,fun _ => e⟩
      · exact ⟨0,fun k => absurd k h⟩
    choose V hV using ex
    refine ⟨V,fun p hp => ⟨fun e => ne hp ?_,fun b => ?_⟩⟩
    · obtain ⟨h₁,_⟩ := bk hp true
      obtain ⟨h₂,_⟩ := bk hp false
      have k := (hV _ h₁).symm.trans ((congrArg (vertexCuffs c) e).trans (hV _ h₂))
      have := (List.Nodup.getElem_inj_iff Ln (i := banks Q (rank p) true)
        (j := banks Q (rank p) false) (hi := by simpa [L] using h₁) (hj := by simpa [L] using h₂)).mp
        (by simpa [L] using k)
      exact this
    · obtain ⟨h,f⟩ := bk hp b
      rw [hV _ h]
      refine List.mem_filter.mpr ⟨hp,?_⟩
      rw [List.contains_iff_mem]
      exact List.mem_map.mpr ⟨_,f,unrank_rank inj hp⟩

#print axioms cell_vertex
end Cells
end
end Klein.Pants.Weave.Paving.Joint
