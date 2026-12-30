import NVertex
import NCross

/-! # The labels of the four pairs of pants
The number of the piece gives a vertex of the reference graph. A crossing
curve then enters and leaves each vertex as the reference circuit does, up
to one global reversal. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Short Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ}

def Turns (c : Mark.L) : Prop := (∀ i j : Fin 7, ∀ p ∈ slots c i, p ∈ slots c j →
    (flow c i p = flow c j p ∧ (Rim.sink c i p).1 = (Rim.sink c j p).1 ∧
      (Rim.source c i p).1 = (Rim.source c j p).1) ∨
    (flow c i p = -flow c j p ∧ (Rim.sink c i p).1 = (Rim.source c j p).1 ∧
      (Rim.source c i p).1 = (Rim.sink c j p).1)) ∧
  (∀ j : Fin 7, ∃ r ∈ slots c j, r ∈ slots c (0:Fin 7).val) ∧
  ∀ j : Fin 7, (slots c j).headD 0 ∈ slots c j ∧ ∀ p ∈ slots c j, p ∈ c
instance (c : Mark.L) : Decidable (Turns c) := by unfold Turns; infer_instance
theorem turns (n : Primitive.Named g c q) : Turns c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem away_map : away C id (c.map rank) = away C rank c := by
  ext z; simp [away]

/-- What the cut provides next to every cuff. -/
structure Labels (J : Frames a) (c : Mark.L) (rank : ℕ → ℕ) (label : C.Point → Fin 4) where
  continuous : letI := quotient a
               letI : TopologicalSpace (Fin 4) := ⊥
               ContinuousOn label (away C rank c)
  A : ∀ p, Axis J 1 (rank p)
  pos : ℕ → Fin 4
  neg : ℕ → Fin 4
  diff : ∀ p ∈ c, pos p ≠ neg p
  ends : ∀ p ∈ c, p ∈ vertexCuffs c (pos p) ∧ p ∈ vertexCuffs c (neg p)
  near : ∀ p ∈ c, ∀ v : Sky, |lo (A p).N v.val| ≤ 0.6 →
    (0 < lo (A p).N v.val → label (down a v) = pos p) ∧
    (lo (A p).N v.val < 0 → label (down a v) = neg p)

theorem labels (J : Frames a) (T : TopologyOn a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) {Q : Complement C.v id (c.map rank)}
    (P : Patches T.plane Q) (H : Potentials P)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) :
    ∃ label : C.Point → Fin 4, Nonempty (Labels J c rank label) := by
  obtain ⟨sep,V,hV⟩ := cell_vertex n m Q
  have sub := (layoutFacts m.layout).2.2.1
  have short' : ∀ i ∈ c.map rank, l i < 4.19 := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact short _ (m.early p (sub hp))
  have apart' : ∀ i ∈ c.map rank, ∀ j ∈ c.map rank, ∀ r s, C.path i r = C.path j s → i = j := by
    intro i hi j hj r s e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hj
    rw [cuffs_apart m hp hp' e]
  let A := fun p => Classical.choice (axis J 1 (rank p))
  have sd (p : ℕ) (hp : p ∈ c) : ∃ e : ℝ, e*e = 1 ∧ ∀ v : Sky, |lo (A p).N v.val| ≤ 0.6 →
      (0 < e*lo (A p).N v.val → pieceOf T P (down a v) = banks Q (rank p) true) ∧
      (e*lo (A p).N v.val < 0 → pieceOf T P (down a v) = banks Q (rank p) false) :=
    sides T P H sys short' apart' (List.mem_map_of_mem hp) (sep p hp).1 (fun b => by
      obtain ⟨r,hr,ne,d,e⟩ := (sep p hp).2 b
      exact ⟨rank r,List.mem_map_of_mem hr,fun e => ne (m.inject (sub hr) (sub hp) e),d,e⟩) (A p)
  have all (p : ℕ) : ∃ x y : Fin 4, p ∈ c → x ≠ y ∧ (p ∈ vertexCuffs c x ∧ p ∈ vertexCuffs c y) ∧
      ∀ v : Sky, |lo (A p).N v.val| ≤ 0.6 →
        (0 < lo (A p).N v.val → V (pieceOf T P (down a v)) = x) ∧
        (lo (A p).N v.val < 0 → V (pieceOf T P (down a v)) = y) := by
    by_cases hp : p ∈ c
    · obtain ⟨e,ee,h⟩ := sd p hp
      obtain ⟨ne,mem⟩ := hV p hp
      rcases mul_self_eq_one_iff.mp ee with rfl|rfl
      · refine ⟨_,_,fun _ => ⟨ne,⟨mem true,mem false⟩,fun v hv => ⟨fun k => ?_,fun k => ?_⟩⟩⟩
        · rw [(h v hv).1 (by linarith only [k])]
        · rw [(h v hv).2 (by linarith only [k])]
      · refine ⟨_,_,fun _ => ⟨ne.symm,⟨mem false,mem true⟩,fun v hv => ⟨fun k => ?_,fun k => ?_⟩⟩⟩
        · rw [(h v hv).2 (by linarith only [k])]
        · rw [(h v hv).1 (by linarith only [k])]
    · exact ⟨0,0,fun h => absurd h hp⟩
  choose x y hxy using all
  refine ⟨fun z => V (pieceOf T P z),⟨?_,A,x,y,fun p hp => (hxy p hp).1,fun p hp => (hxy p hp).2.1,
    fun p hp => (hxy p hp).2.2⟩⟩
  letI := quotient a
  letI : TopologicalSpace (Fin 4) := ⊥
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := discreteTopology_bot _
  have h := piece_continuous T P
  rw [away_map] at h
  exact (continuous_of_discreteTopology (f := V)).comp_continuousOn h

namespace Labels
variable {J : Frames a} {label : C.Point → Fin 4} (L : Labels J c rank label)
  (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

/-- The label on the side of p that a positive (true) or negative crossing enters. -/
def into (p : ℕ) (e : ℤ) : Fin 4 := if e = 1 then L.neg p else L.pos p

include n m in
theorem crossing {t p : ℕ} (ht : t ∈ g) (tc : t ∉ c) (hp : p ∈ itineraryOf c t) {r : ℝ}
    (hr : ∃ s, C.path (rank t) r = C.path (rank p) s) {e : ℤ} (sg : Mark.Sign e) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ, 0 < δ → δ < η →
      label (C.path (rank t) (r+e*δ)) =
        L.into p (e*form (C.v (rank t)) (C.v (rank p))) := by
  have hc := ((turns n).2.2 (circuitOf c t)).2 p hp
  have one := Transit.hit n m ht tc hp
  have hit := C.center one
  set r₀ := (C.cross (rank t) (rank p)).1
  set s₀ := (C.cross (rank t) (rank p)).2
  have card : (C.toFamily.pairs (rank t) (rank p)).card = 1 := by rw [←C.card]; exact one
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mem {x : V} (h : x ∈ C.toFamily.hits (rank t) (rank p)) : x = z := by
    have := C.toFamily.mem.mpr h
    rwa [hz,Finset.mem_singleton] at this
  have fm : form (C.v (rank t)) (C.v (rank p)) =
      C.toFamily.sign (rank t) (rank p) (C.cross (rank t) (rank p)) := by
    have := C.poincare (rank t) (rank p)
    rw [hz,Finset.sum_singleton,←mem hit] at this
    exact this.symm
  have same (u : ℝ) : C.path (rank t) (r+u) = C.path (rank t) (r₀+u) := by
    obtain ⟨s,hs⟩ := hr
    obtain ⟨s',hs',es⟩ := C.toFamily.inPeriod (rank p) s
    have L₀ := C.positiveLength (rank t)
    have mr : toIcoMod L₀ 0 r ∈ Set.Ico 0 (l (rank t)) := toIcoMod_mem_Ico' L₀ r
    have pr (w : ℝ) : C.path (rank t) (toIcoMod L₀ 0 r+w) = C.path (rank t) (r+w) := by
      have : toIcoMod L₀ 0 r+w = r+w-toIcoDiv L₀ 0 r • l (rank t) := by unfold toIcoMod; ring
      rw [this]; exact (C.primitive (rank t)).sub_zsmul_eq _
    have h₀ : C.path (rank t) (toIcoMod L₀ 0 r) = C.path (rank t) r := by simpa using pr 0
    have h : ((toIcoMod L₀ 0 r,s') : V) ∈ C.toFamily.hits (rank t) (rank p) :=
      ⟨hit.1,mr,hs',h₀.trans (hs.trans es.symm)⟩
    have : toIcoMod L₀ 0 r = r₀ := congrArg Prod.fst ((mem h).trans (mem hit).symm)
    rw [←pr,this]
  obtain ⟨f,hf⟩ := crossing_side (J := J) hit.2.2.2 (L.A p)
  set d := det (C.tangent (rank t) r₀) (C.tangent (rank p) s₀)
  have d₀ : d ≠ 0 := C.transverse _ _ hit.1 _ _ hit.2.2.2
  have da := abs_pos.mpr d₀
  have eR : (e:ℝ)*e = 1 := by rcases sg with rfl|rfl <;> norm_num
  have ea : |(e:ℝ)| = 1 := by rcases sg with rfl|rfl <;> norm_num
  have sh (δ : ℝ) : sinh (e*δ) = e*sinh δ := by rcases sg with rfl|rfl <;> simp
  refine ⟨arsinh (0.6/|d|),arsinh_pos_iff.mpr (div_pos (by norm_num) da),fun δ δ₀ δ₁ => ?_⟩
  have s₁ := sinh_pos_iff.mpr δ₀
  have small : sinh δ*|d| ≤ 0.6 := by
    have := sinh_lt_sinh.mpr δ₁
    rw [sinh_arsinh,lt_div_iff₀ da] at this
    exact this.le
  have val := hf (e*δ)
  rw [sh] at val
  have lab := L.near p hc (move J f (line a (rank t) (r₀+e*δ))) (by
    rw [val,abs_neg,abs_mul,abs_mul,ea,one_mul,abs_of_pos s₁]; exact small)
  rw [down_move,down_line,←same,val] at lab
  have sgn : (C.toFamily.sign (rank t) (rank p) (C.cross (rank t) (rank p)) = 1 ∧ 0 < d) ∨
      (C.toFamily.sign (rank t) (rank p) (C.cross (rank t) (rank p)) = -1 ∧ d < 0) := by
    unfold Family.sign
    split
    · rename_i h; exact Or.inl ⟨rfl,h⟩
    · rename_i h; exact Or.inr ⟨rfl,lt_of_le_of_ne (not_lt.mp h) d₀⟩
  rw [fm]
  rcases sgn with ⟨h,k⟩|⟨h,k⟩ <;> rcases sg with rfl|rfl <;> rw [h] <;> unfold into
  · rw [if_pos (by norm_num)]
    exact lab.2 (by have := mul_pos s₁ k; push_cast; linarith only [this])
  · rw [if_neg (by norm_num)]
    exact lab.1 (by have := mul_pos s₁ k; push_cast; linarith only [this])
  · rw [if_neg (by norm_num)]
    exact lab.1 (by have := mul_neg_of_pos_of_neg s₁ k; push_cast; linarith only [this])
  · rw [if_pos (by norm_num)]
    exact lab.2 (by have := mul_neg_of_pos_of_neg s₁ k; push_cast; linarith only [this])

#print axioms crossing
end Labels
end
end Klein.Pants.Weave.Paving.Joint
