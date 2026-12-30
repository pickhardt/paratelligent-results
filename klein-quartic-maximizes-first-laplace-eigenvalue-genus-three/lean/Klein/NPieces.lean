import NNormal

/-! # The pieces of the cut surface
The complement of disjoint simple closed geodesics is a finite union of connected
open pieces. Each is the interior of a compact surface with geodesic boundary: its
area is given by Gauss-Bonnet, and each side of each curve lies in one piece. This
is the classification of surfaces. The two-coloured normal data follow from it. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} {c : Primitive.L}

/-- The signed height of a side: `true` is the right side of the oriented geodesic. -/
def toward (b : Bool) (x : ℝ) : ℝ := if b then -x else x

/-- The surface cut along disjoint simple closed geodesics. -/
structure Pieces (h : GenusThree S) (H : Homology G) (c : Primitive.L) where
  parts : Complement H.cycles.v id c
  piece : ℕ → Set S.Point
  isOpen : ∀ n < parts.cells.length, IsOpen (piece n)
  connected : ∀ n < parts.cells.length, IsConnected (piece n)
  disjoint : ∀ n < parts.cells.length, ∀ m < parts.cells.length, n ≠ m → Disjoint (piece n) (piece m)
  cover : ∀ x, x ∈ offCut G c ↔ ∃ n < parts.cells.length, x ∈ piece n
  area : ∀ n (hn : n < parts.cells.length), (h.area G.loops).real (piece n) = parts.cells[n].area
  bank : ∀ i ∈ c, ∀ b s, ∀ᶠ x in 𝓝[>] (0:ℝ), S.cls (spot G i (toward b x) s) ∈ piece (banks parts i b)
  markings : c.length = 1 → ∀ n (hn : n < parts.cells.length), parts.cells[n].genus = 1 →
    Nonempty (Short.PrimitivePairs l (c.map l).sum)

/-! ### A neighbourhood of a point of a curve -/

/-- Near a point of a curve there are no other points of the curves. -/
theorem curve_box (h : S.Discrete) (E : Embedded G c) {i : ℕ} (hi : i ∈ c) (s : ℝ) :
    ∀ᶠ v in 𝓝 (G.lift i s), S.cls v ∉ offCut G c → height G i v = 0 := by
  haveI : LocallyCompactSpace Sky := S.plane.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK,nK⟩ := exists_compact_mem_nhds (G.lift i s)
  let B (j : ℕ) : Set Sky := (fun p : V => spot G j p.1 p.2) '' (Icc 0 0 ×ˢ Icc 0 (l j))
  have hB (j : ℕ) : IsCompact (B j) := (isCompact_Icc.prod isCompact_Icc).image (spot_cont G j)
  have near (j : ℕ) (hj : j ∈ c) : ∀ᶠ v in 𝓝 (G.lift i s), ∀ γ ∈ {γ : S.Δ | ((γ • ·) '' K) ∩ B j ≠ ∅},
      height G j (γ • v) = 0 → height G i v = 0 := by
    rw [eventually_all_finite (h K (B j) hK (hB j))]
    intro γ _
    by_cases z : height G j (γ • G.lift i s) = 0
    · obtain ⟨rfl,n,rfl⟩ := foot_same E hi hj γ s z
      exact .of_forall fun v hv => by rwa [height_shift] at hv
    · have co : Continuous fun v : Sky => height G j (γ • v) := by
        have : Continuous fun v : Sky => (γ • v : Sky).val := continuous_subtype_val.comp (continuous_const_smul γ)
        unfold height rise lor Lifted.dot
        fun_prop
      filter_upwards [co.continuousAt.eventually_ne z] with v hv k
      exact absurd k hv
  have all : ∀ᶠ v in 𝓝 (G.lift i s), ∀ j ∈ {j | j ∈ c}, ∀ γ ∈ {γ : S.Δ | ((γ • ·) '' K) ∩ B j ≠ ∅},
      height G j (γ • v) = 0 → height G i v = 0 :=
    (eventually_all_finite (List.finite_toSet c)).mpr near
  filter_upwards [all,nK] with v hv vK no
  simp only [offCut,mem_setOf_eq,not_forall,not_not] at no
  obtain ⟨j,hj,t,e⟩ := no
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp e.symm
  have k : γ • v = G.lift j t := Subtype.ext hγ
  have z : height G j (γ • v) = 0 := by rw [k,←spot_zero,height_spot]
  obtain ⟨n,r,hr,q⟩ := spot_period (G := G) j (γ • v)
  rw [z] at q
  refine hv j hj (G.axis j^n*γ) ?_ (by rw [mul_smul,height_shift]; exact z)
  exact Nonempty.ne_empty ⟨(G.axis j^n*γ) • v,⟨v,vK,rfl⟩,(0,r),⟨⟨le_rfl,le_rfl⟩,hr.1,hr.2.le⟩,by rw [mul_smul,q]⟩

/-- Coordinates around a point of a curve. -/
def box (G : Geodesics S l) (i : ℕ) (s δ : ℝ) : Set Sky := (fun p : V => spot G i p.1 p.2) '' (Ioo (-δ) δ ×ˢ Ioo (s-δ) (s+δ))

theorem height_cont (i : ℕ) : Continuous (height G i) := by
  unfold height rise lor Lifted.dot
  fun_prop

/-- The distance and length coordinates as a homeomorphism. -/
theorem spot_open (i : ℕ) : IsOpenMap fun p : V => spot G i p.1 p.2 := by
  have e : (fun p : V => spot G i p.1 p.2) = fun p => (G.turn i 0)⁻¹ • S.plane (tube G i (-p.1,p.2)) := by
    funext p; rw [tube_spot,inv_smul_smul,neg_neg]
  rw [e]
  have n : IsOpenMap fun p : V => ((-p.1,p.2) : V) := ((Homeomorph.neg ℝ).prodCongr (.refl ℝ)).isOpenMap
  exact (isOpenMap_smul _).comp (S.plane.isOpenMap.comp ((tube G i).isOpenMap.comp n))

theorem box_open (i : ℕ) (s δ : ℝ) : IsOpen (box G i s δ) := spot_open i _ (isOpen_Ioo.prod isOpen_Ioo)
theorem box_mem (i : ℕ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) : G.lift i s ∈ box G i s δ :=
  ⟨(0,s),⟨⟨neg_neg_of_pos hδ,hδ⟩,sub_lt_self s hδ,lt_add_of_pos_right s hδ⟩,spot_zero G i s⟩

theorem box_small (h : S.Discrete) (E : Embedded G c) {i : ℕ} (hi : i ∈ c) (s : ℝ) :
    ∃ δ > 0, ∀ v ∈ box G i s δ, S.cls v ∉ offCut G c → height G i v = 0 := by
  have k := curve_box h E hi s
  rw [←spot_zero] at k
  have co : ContinuousAt (fun p : V => spot G i p.1 p.2) (0,s) := (spot_cont G i).continuousAt
  obtain ⟨δ,hδ,b⟩ := Metric.eventually_nhds_iff.mp (co.eventually k)
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨p,⟨h1,h2⟩,rfl⟩
  refine b ?_
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
  change (-δ < p.1-0 ∧ p.1-0 < δ) ∧ -δ < p.2-s ∧ p.2-s < δ
  exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,by linarith [h2.1],by linarith [h2.2]⟩

/-- Half of the box, on one side of the curve. -/
def half (G : Geodesics S l) (i : ℕ) (s δ : ℝ) (b : Bool) : Set Sky :=
  (fun p : V => spot G i (toward b p.1) p.2) '' (Ioo 0 δ ×ˢ Ioo (s-δ) (s+δ))

theorem toward_cont (b : Bool) : Continuous (toward b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem half_cont (i : ℕ) (b : Bool) : Continuous fun p : V => spot G i (toward b p.1) p.2 :=
by
  have k : Continuous fun p : V => ((toward b p.1,p.2) : V) := ((toward_cont b).comp continuous_fst).prodMk continuous_snd
  exact Continuous.comp (g := fun p : V => spot G i p.1 p.2) (f := fun p : V => ((toward b p.1,p.2) : V)) (spot_cont G i) k

theorem half_connected (i : ℕ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : Bool) : IsConnected (half G i s δ b) := by
  refine ⟨((nonempty_Ioo.mpr hδ).prod (nonempty_Ioo.mpr (by linarith))).image _,?_⟩
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (half_cont i b).continuousOn

theorem box_split {i : ℕ} {s δ : ℝ} {v : Sky} (hv : v ∈ box G i s δ) : height G i v = 0 ∨ ∃ b, v ∈ half G i s δ b := by
  obtain ⟨⟨x,t⟩,⟨h1,h2⟩,rfl⟩ := hv
  simp only [height_spot]
  rcases lt_trichotomy x 0 with n|n|n
  · exact .inr ⟨true,(-x,t),⟨⟨neg_pos.mpr n,neg_lt.mp h1.1⟩,h2⟩,by simp [toward]⟩
  · exact .inl n
  · exact .inr ⟨false,(x,t),⟨⟨n,h1.2⟩,h2⟩,by simp [toward]⟩

theorem half_box {i : ℕ} {s δ : ℝ} {b : Bool} : half G i s δ b ⊆ box G i s δ := by
  rintro _ ⟨⟨x,t⟩,⟨h1,h2⟩,rfl⟩
  refine ⟨(toward b x,t),⟨?_,h2⟩,rfl⟩
  have := h1.1; have := h1.2
  cases b
  · exact ⟨by simp only [toward]; simp; linarith,by simpa [toward]⟩
  · exact ⟨by simpa [toward],by simp only [toward]; simp; linarith⟩

theorem half_height {i : ℕ} {s δ : ℝ} {b : Bool} {v : Sky} (hv : v ∈ half G i s δ b) : 0 < toward b (height G i v) := by
  obtain ⟨⟨x,t⟩,⟨h1,_⟩,rfl⟩ := hv
  rw [height_spot]
  cases b <;> simpa [toward] using h1.1

namespace Pieces
variable {h : GenusThree S} {H : Homology G} (P : Pieces h H c)

/-- A connected set off the curves that meets a piece lies in it. -/
theorem inside {A : Set S.Point} (hA : IsPreconnected A) (o : A ⊆ offCut G c) {n : ℕ} (hn : n < P.parts.cells.length)
    (m : (A ∩ P.piece n).Nonempty) : A ⊆ P.piece n := by
  let R : Set S.Point := ⋃ k ∈ {k | k < P.parts.cells.length ∧ k ≠ n}, P.piece k
  have oR : IsOpen R := isOpen_biUnion fun k hk => P.isOpen k hk.1
  have cov : A ⊆ P.piece n ∪ R := by
    intro x hx
    obtain ⟨k,hk,xk⟩ := (P.cover x).mp (o hx)
    by_cases e : k = n
    · subst e; exact .inl xk
    · exact .inr (mem_biUnion (show k ∈ {k | k < P.parts.cells.length ∧ k ≠ n} from ⟨hk,e⟩) xk)
  have d : Disjoint (P.piece n) R := by
    refine disjoint_iUnion₂_right.mpr fun k hk => P.disjoint n hn k hk.1 (Ne.symm hk.2)
  exact hA.subset_left_of_subset_union (P.isOpen n hn) oR d cov m

theorem half_inside {i : ℕ} (hi : i ∈ c) {s δ : ℝ} (hδ : 0 < δ)
    (small : ∀ v ∈ box G i s δ, S.cls v ∉ offCut G c → height G i v = 0) (b : Bool) :
    S.cls '' half G i s δ b ⊆ P.piece (banks P.parts i b) := by
  refine P.inside ((half_connected i s hδ b).isPreconnected.image _ S.cls_cont.continuousOn) ?_ (bank_valid P.parts hi b) ?_
  · rintro _ ⟨v,hv,rfl⟩
    by_contra no
    have z := small v (half_box hv) no
    have := half_height hv
    rw [z] at this
    cases b <;> simp [toward] at this
  · have k : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    obtain ⟨x,hx,mx⟩ := ((P.bank i hi b s).and k).exists
    exact ⟨_,⟨_,⟨(x,s),⟨mx,by constructor <;> linarith⟩,rfl⟩,rfl⟩,hx⟩

/-- A piece whose closure contains a point of a curve is a side of that curve. -/
theorem bank_near (E : Embedded G c) {i : ℕ} (hi : i ∈ c) (s : ℝ) {n : ℕ} (hn : n < P.parts.cells.length)
    (m : G.path i s ∈ closure (P.piece n)) : ∃ b, n = banks P.parts i b := by
  obtain ⟨δ,hδ,small⟩ := box_small h.discrete E hi s
  obtain ⟨x,⟨v,hv,rfl⟩,hx⟩ := mem_closure_iff.mp m _ (S.cls_open _ (box_open i s δ)) ⟨_,box_mem i s hδ,rfl⟩
  have off := (P.cover _).mpr ⟨n,hn,hx⟩
  rcases box_split hv with z|⟨b,hb⟩
  · obtain ⟨t,k⟩ := spot_onto G i v
    rw [z,spot_zero] at k
    exact absurd (congrArg S.cls k) (off i hi t)
  · refine ⟨b,?_⟩
    by_contra ne
    exact disjoint_left.mp (P.disjoint n hn _ (bank_valid P.parts hi b) ne) hx (P.half_inside hi hδ small b ⟨v,hb,rfl⟩)

/-- Every point in the closure of two different pieces lies on a common curve. -/
theorem common (E : Embedded G c) {n m : ℕ} (hn : n < P.parts.cells.length) (hm : m < P.parts.cells.length) (ne : n ≠ m) {x : S.Point}
    (xn : x ∈ closure (P.piece n)) (xm : x ∈ closure (P.piece m)) :
    ∃ i ∈ c, ∃ b, n = banks P.parts i b ∧ m = banks P.parts i (!b) ∧ ∃ t, x = G.path i t := by
  by_cases o : x ∈ offCut G c
  · obtain ⟨k,hk,xk⟩ := (P.cover x).mp o
    have a (r : ℕ) (hr : r < P.parts.cells.length) (xr : x ∈ closure (P.piece r)) : r = k := by
      by_contra q
      obtain ⟨y,yk,yr⟩ := mem_closure_iff.mp xr _ (P.isOpen k hk) xk
      exact disjoint_left.mp (P.disjoint r hr k hk q) yr yk
    exact absurd ((a n hn xn).trans (a m hm xm).symm) ne
  · simp only [offCut,mem_setOf_eq,not_forall,not_not] at o
    obtain ⟨i,hi,t,rfl⟩ := o
    obtain ⟨b,hb⟩ := P.bank_near E hi t hn xn
    obtain ⟨d,hd⟩ := P.bank_near E hi t hm xm
    refine ⟨i,hi,b,hb,?_,t,rfl⟩
    have : d = !b := by
      cases b <;> cases d <;> first | rfl | exact absurd (hb.trans hd.symm) ne
    rw [←this]; exact hd

/-- Every piece is adjacent to a curve, unless there are none. -/
theorem flagged (E : Embedded G c) (hc : c ≠ []) {n : ℕ} (hn : n < P.parts.cells.length) : ∃ i ∈ c, ∃ b, n = banks P.parts i b := by
  by_contra! no
  have cl : IsClosed (P.piece n) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases o : x ∈ offCut G c
    · obtain ⟨k,hk,xk⟩ := (P.cover x).mp o
      by_cases e : n = k
      · rw [e]; exact xk
      · obtain ⟨y,yk,yr⟩ := mem_closure_iff.mp hx _ (P.isOpen k hk) xk
        exact absurd yk (disjoint_left.mp (P.disjoint n hn k hk e) yr)
    · simp only [offCut,mem_setOf_eq,not_forall,not_not] at o
      obtain ⟨i,hi,t,rfl⟩ := o
      obtain ⟨b,hb⟩ := P.bank_near E hi t hn hx
      exact absurd hb (no i hi b)
  haveI : PreconnectedSpace S.Point := by
    refine ⟨?_⟩
    rw [←(S.project_onto).range_eq]
    exact isPreconnected_range S.project_cont
  have u := IsClopen.eq_univ ⟨cl,P.isOpen n hn⟩ (P.connected n hn).nonempty
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil c hc
  exact (P.cover _).mpr ⟨n,hn,u ▸ mem_univ (G.path i 0)⟩ i hi 0 rfl

end Pieces

#print axioms Pieces.common
#print axioms Pieces.flagged
end
end Klein.Fuchs
