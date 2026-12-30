import NPieces

/-! # The colouring given by a separating system of curves
When the two sides of every curve lie in pieces of different colours, the areas of
the two colours are given by Gauss-Bonnet. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} {c : Primitive.L} {h : GenusThree S} {H : Homology G}

/-! ### Counting flags -/

theorem flag_mem (q : Complement H.cycles.v id c) {r : Region} (hr : r ∈ q.cells) {u : Flag} (hu : u ∈ r.flags) : u.1 ∈ c := by
  have m : u ∈ (q.cells.map Region.flags).flatten := List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,hu⟩
  have := q.copies.mem_iff.mp m
  rcases List.mem_append.mp this with k|k <;> obtain ⟨i,hi,rfl⟩ := List.mem_map.mp k <;> exact hi

theorem flag_bank (n : c.Nodup) (q : Complement H.cycles.v id c) {k : ℕ} (hk : k < q.cells.length) {u : Flag} (hu : u ∈ q.cells[k].flags) :
    banks q u.1 u.2 = k := by
  have hc := flag_mem q (List.getElem_mem hk) hu
  have lt := bank_valid q hc u.2
  have mem : (u.1,u.2) ∈ q.cells[banks q u.1 u.2].flags := of_decide_eq_true (List.findIdx_getElem (w := lt))
  have nd : ((q.cells.map Region.flags).flatten).Nodup := by
    refine q.copies.nodup_iff.mpr ?_
    refine List.Nodup.append (n.map fun a b e => congrArg Prod.fst e) (n.map fun a b e => congrArg Prod.fst e) ?_
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,e⟩ := List.mem_map.mp hy
    exact absurd (congrArg Prod.snd e) (by simp)
  by_contra ne
  have pw := (List.pairwise_map.mp (List.nodup_flatten.mp nd).2)
  rcases lt_or_gt_of_ne ne with a|a
  · exact List.pairwise_iff_getElem.mp pw _ _ lt hk a mem hu
  · exact List.pairwise_iff_getElem.mp pw _ _ hk lt a hu mem

theorem one_side (A B : ℕ) {x y : Bool} (g : x ≠ y) (e : Bool) :
    A+(if (x == e) = true then 1 else 0)+(B+(if (y == e) = true then 1 else 0)) = A+B+1 := by
  cases x <;> cases y <;> cases e <;> simp at g ⊢ <;> omega

variable (f : ℕ → Bool)

/-- The number of boundary circles of one colour. -/
theorem flag_count (n : c.Nodup) (q : Complement H.cycles.v id c) (hf : ∀ i ∈ c, f (banks q i false) ≠ f (banks q i true)) (e : Bool) :
    ∑ k : Fin q.cells.length, (if f k = e then q.cells[k].flags.length else 0) = c.length := by
  let p : Flag → Bool := fun u => f (banks q u.1 u.2) == e
  have a (k : Fin q.cells.length) : (if f k = e then q.cells[k].flags.length else 0) = q.cells[k].flags.countP p := by
    have b (u : Flag) (hu : u ∈ q.cells[k].flags) : p u = (f k == e) := by
      simp only [p]; rw [flag_bank n q k.isLt hu]
    split
    · rename_i g
      exact (List.countP_eq_length.mpr fun u hu => by rw [b u hu,g]; simp).symm
    · rename_i g
      exact (List.countP_eq_zero.mpr fun u hu => by rw [b u hu]; simpa using g).symm
  rw [Finset.sum_congr rfl fun k _ => a k]
  have t : ∑ k : Fin q.cells.length, q.cells[k].flags.countP p = ((q.cells.map Region.flags).flatten).countP p := by
    rw [List.countP_flatten,List.map_map]
    exact Fin.sum_univ_fun_getElem q.cells fun r => r.flags.countP p
  rw [t,q.copies.countP_eq,List.countP_append,List.countP_map,List.countP_map]
  have s (d : Primitive.L) (hd : ∀ i ∈ d, i ∈ c) : d.countP (p ∘ fun i => (i,false))+d.countP (p ∘ fun i => (i,true)) = d.length := by
    induction d with
    | nil => rfl
    | cons i d ih =>
      have r := ih fun j hj => hd j (List.mem_cons_of_mem _ hj)
      have g := hf i (hd i List.mem_cons_self)
      rw [List.countP_cons,List.countP_cons,List.length_cons,←r]
      generalize d.countP (p ∘ fun i => (i,false)) = A
      generalize d.countP (p ∘ fun i => (i,true)) = B
      exact one_side A B g e
  exact s c fun _ h => h

namespace Pieces
variable (P : Pieces h H c)

open Classical in
/-- The colour of a point. -/
def colour (x : S.Point) : Bool := if hx : ∃ n < P.parts.cells.length, x ∈ P.piece n then f hx.choose else false

theorem colour_piece {n : ℕ} (hn : n < P.parts.cells.length) {x : S.Point} (hx : x ∈ P.piece n) : P.colour f x = f n := by
  have e : ∃ n < P.parts.cells.length, x ∈ P.piece n := ⟨n,hn,hx⟩
  rw [colour,dif_pos e]
  congr 1
  by_contra k
  exact disjoint_left.mp (P.disjoint _ e.choose_spec.1 _ hn k) e.choose_spec.2 hx

/-- The union of the pieces of one colour. -/
def part (e : Bool) : Set S.Point := ⋃ n : Fin P.parts.cells.length, if f n = e then P.piece n else ∅

theorem part_open (e : Bool) : IsOpen (P.part f e) := by
  refine isOpen_iUnion fun n => ?_
  split
  · exact P.isOpen n n.isLt
  · exact isOpen_empty

theorem colour_part {x : S.Point} (hx : x ∈ offCut G c) (e : Bool) : P.colour f x = e ↔ x ∈ P.part f e := by
  constructor
  · intro k
    obtain ⟨n,hn,xn⟩ := (P.cover x).mp hx
    rw [P.colour_piece f hn xn] at k
    exact mem_iUnion.mpr ⟨⟨n,hn⟩,by rw [if_pos k]; exact xn⟩
  · intro k
    obtain ⟨n,m⟩ := mem_iUnion.mp k
    split at m
    · rename_i g; rw [P.colour_piece f n.isLt m,g]
    · exact absurd m (not_mem_empty _)

theorem part_area (e : Bool) : (h.area G.loops).real (P.part f e) =
    ∑ n : Fin P.parts.cells.length, if f n = e then P.parts.cells[n].area else 0 := by
  haveI := h.finite G.loops
  rw [part,measureReal_iUnion_fintype]
  · refine Finset.sum_congr rfl fun n _ => ?_
    split
    · exact P.area n n.isLt
    · simp
  · intro n m k
    change Disjoint (ite _ _ _) (ite _ _ _)
    split <;> split <;> first | exact P.disjoint n n.isLt m m.isLt (fun q => k (Fin.ext q)) | simp
  · intro n
    split
    · exact (P.isOpen n n.isLt).measurableSet
    · exact .empty

theorem offCut_disjoint {x : S.Point} {n : ℕ} (hn : n < P.parts.cells.length) (hx : x ∈ P.piece n) : x ∈ offCut G c := (P.cover x).mpr ⟨n,hn,hx⟩

include P in
/-- The curves have no area. -/
theorem cut_null : (h.area G.loops) (offCut G c)ᶜ = 0 := by
  haveI := h.finite G.loops
  have o : offCut G c = P.part (fun _ => true) true := by
    ext x; exact ⟨fun k => (P.colour_part (fun _ => true) k true).mp (by
        obtain ⟨n,hn,xn⟩ := (P.cover x).mp k
        exact P.colour_piece _ hn xn),fun k => by
      obtain ⟨n,m⟩ := mem_iUnion.mp k
      rw [if_pos rfl] at m
      exact P.offCut_disjoint n.isLt m⟩
  have a : (h.area G.loops).real (offCut G c) = 8*Real.pi := by
    rw [o,P.part_area,←P.parts.area]
    simp only [if_true]
    exact Fin.sum_univ_fun_getElem P.parts.cells Region.area
  have m : MeasurableSet (offCut G c) := by rw [o]; exact (P.part_open _ _).measurableSet
  have t : (h.area G.loops).real univ = 8*Real.pi := by
    rw [measureReal_def,h.toClosed.area_real G.loops,h.total,ENNReal.toReal_ofReal (by positivity)]
  have k := measureReal_compl (μ := h.area G.loops) m
  rw [a,t,sub_self] at k
  exact (measureReal_eq_zero_iff).mp k

theorem colour_area (e : Bool) : (h.area G.loops).real {x | P.colour f x = e} = (h.area G.loops).real (P.part f e) := by
  refine measureReal_congr ?_
  filter_upwards [measure_zero_iff_ae_nmem.mp P.cut_null] with x hx
  exact propext (P.colour_part f (not_not.mp hx) e)

variable {f}

theorem colouring (hc : c ≠ []) (hf : ∀ i ∈ c, f (banks P.parts i false) ≠ f (banks P.parts i true)) : Colour G c (P.colour f) where
  split e := by
    have o := offCut_open (G := G) h.discrete hc
    have k (e : Bool) : MeasurableSet ({x | P.colour f x = e} ∩ offCut G c) := by
      have : {x | P.colour f x = e} ∩ offCut G c = P.part f e ∩ offCut G c := by
        ext x; exact and_congr_left fun hx => P.colour_part f hx e
      rw [this]; exact ((P.part_open f e).inter o).measurableSet
    have off {x : S.Point} (hx : x ∉ offCut G c) : P.colour f x = false := by
      rw [colour,dif_neg fun k => hx ((P.cover x).mpr k)]
    cases e
    · have : {x | P.colour f x = false} = ({x | P.colour f x = true} ∩ offCut G c)ᶜ := by
        ext x
        simp only [mem_setOf_eq,mem_compl_iff,mem_inter_iff,not_and]
        constructor
        · intro a b; rw [a] at b; exact absurd b (by simp)
        · intro a
          by_cases hx : x ∈ offCut G c
          · by_contra b; exact a (by simpa using b) hx
          · exact off hx
      rw [this]; exact (k true).compl
    · have : {x | P.colour f x = true} = {x | P.colour f x = true} ∩ offCut G c := by
        ext x
        refine ⟨fun a => ⟨a,?_⟩,fun a => a.1⟩
        by_contra hx
        have := off hx
        rw [a] at this; exact absurd this (by simp)
      rw [this]; exact k true
  stay x hx := by
    obtain ⟨n,hn,xn⟩ := (P.cover x).mp hx
    filter_upwards [(P.isOpen n hn).mem_nhds xn] with y hy
    rw [P.colour_piece f hn hy,P.colour_piece f hn xn]
  bank e i hi := by
    have key (b : Bool) (hb : f (banks P.parts i b) = e) : ∀ s, ∀ᶠ x in 𝓝[>] (0:ℝ),
        P.colour f (S.cls (spot G i (toward b x) s)) = e ∧ P.colour f (S.cls (spot G i (toward (!b) x) s)) = !e := by
      intro s
      filter_upwards [P.bank i hi b s,P.bank i hi (!b) s] with x hx hy
      rw [P.colour_piece f (bank_valid P.parts hi b) hx,P.colour_piece f (bank_valid P.parts hi (!b)) hy,hb]
      refine ⟨rfl,?_⟩
      have := hf i hi
      cases b <;> cases e <;> simp_all
    by_cases g : f (banks P.parts i false) = e
    · refine ⟨1,.inl rfl,fun s => ?_⟩
      have := key false g s
      simpa [toward] using this
    · have g' : f (banks P.parts i true) = e := by
        have := hf i hi
        revert g this
        cases f (banks P.parts i false) <;> cases f (banks P.parts i true) <;> cases e <;> simp
      refine ⟨-1,.inr rfl,fun s => ?_⟩
      have := key true g' s
      simpa [toward] using this

open Classical in
/-- The normal data of a separating system. -/
def normals (E : Embedded G c) (n : c.Nodup) (hc : c ≠ []) (hf : ∀ i ∈ c, f (banks P.parts i false) ≠ f (banks P.parts i true)) :
    Normals l h G c.length (c.map l).sum := by
  let genus (e : Bool) : ℕ := ∑ k : Fin P.parts.cells.length, if f k = e then P.parts.cells[k].genus else 0
  let count (e : Bool) : ℕ := ∑ k : Fin P.parts.cells.length, if f k = e then 1 else 0
  have some (e : Bool) : ∃ i ∈ c, ∃ b, f (banks P.parts i b) = e := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil c hc
    have := hf i hi
    by_cases g : f (banks P.parts i false) = e
    · exact ⟨i,hi,false,g⟩
    · refine ⟨i,hi,true,?_⟩
      revert g this
      cases f (banks P.parts i false) <;> cases f (banks P.parts i true) <;> cases e <;> simp
  have only (one : c.length = 1) (e : Bool) : ∃ k : Fin P.parts.cells.length, ∀ j : Fin P.parts.cells.length, f j = e ↔ j = k := by
    obtain ⟨i,hi,b,hb⟩ := some e
    refine ⟨⟨banks P.parts i b,bank_valid P.parts hi b⟩,fun j => ⟨fun hj => ?_,fun hj => by rw [hj]; exact hb⟩⟩
    obtain ⟨i',hi',b',e'⟩ := P.flagged E hc j.isLt
    have ii : i' = i := by
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      rw [List.mem_singleton] at hi hi'; rw [hi,hi']
    subst ii
    apply Fin.ext
    change (j:ℕ) = _
    rw [e'] at hj ⊢
    have := hf i' hi
    cases b <;> cases b' <;> first | rfl | (exfalso; apply this; rw [hb,hj])
  refine (P.colouring hc hf).normals h hc E n genus count (fun e => ?_) (fun e => ?_) (fun one e => ?_) (fun one e g => ?_)
  · rw [P.colour_area,P.part_area]
    have t := flag_count f n P.parts hf e
    have t' : ((c.length:ℕ):ℝ) = ∑ k : Fin P.parts.cells.length, (if f k = e then (P.parts.cells[k].flags.length:ℝ) else 0) := by
      rw [←t]; push_cast; rfl
    rw [t']
    simp only [genus,count]
    push_cast
    rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split
    · rw [P.parts.cells[k].gb]; ring
    · ring
  · rw [P.colour_area,P.part_area]
    obtain ⟨i,hi,b,hb⟩ := some e
    refine Finset.sum_pos' (fun k _ => ?_) ⟨⟨banks P.parts i b,bank_valid P.parts hi b⟩,Finset.mem_univ _,?_⟩
    · split
      · exact (P.parts.cells[k]).positive.le
      · exact le_rfl
    · rw [if_pos hb]; exact (P.parts.cells[banks P.parts i b]'(bank_valid P.parts hi b)).positive
  · obtain ⟨k,hk⟩ := only one e
    simp only [count,hk,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · obtain ⟨k,hk⟩ := only one e
    simp only [genus,hk,Finset.sum_ite_eq',Finset.mem_univ,if_true] at g
    exact P.markings one k k.isLt g

#print axioms normals
end Pieces
end
end Klein.Fuchs
