import NColour
import Mathlib.Topology.Connected.LocPathConnected

/-! # Lifted pieces
Every piece of the cut surface is the image of a connected subset of the plane with
compact closure, which contains a half disc on every side of a curve that belongs
to the piece. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} {c : Primitive.L} {h : GenusThree S} {H : Homology G}

theorem project_smul (γ : S.Δ) (v : V) : S.project (γ • v) = S.project v := ((S.project_eq _ _).mpr ⟨γ,rfl⟩).symm

/-- A component of the preimage of a connected open set covers it, and every
connected subset of the preimage has a translate in it. -/
theorem component_moves {O : Set S.Point} (oO : IsOpen O) (cO : IsPreconnected O) {v : V} (hv : S.project v ∈ O)
    {A : Set V} (hA : IsConnected A) (sub : A ⊆ S.project ⁻¹' O) :
    ∃ γ : S.Δ, (γ • ·) '' A ⊆ connectedComponentIn (S.project ⁻¹' O) v := by
  set P := S.project ⁻¹' O
  set W := connectedComponentIn P v
  have oP : IsOpen P := oO.preimage S.project_cont
  have oW : IsOpen W := oP.connectedComponentIn
  have move {B : Set V} (hB : IsPreconnected B) (sB : B ⊆ P) (γ : S.Δ) {b : V} (hb : b ∈ B) (m : γ • b ∈ W) : (γ • ·) '' B ⊆ W := by
    have e : connectedComponentIn P (γ • b) = W := (connectedComponentIn_eq m).symm
    rw [←e]
    refine (hB.image _ (continuous_const_smul γ).continuousOn).subset_connectedComponentIn ⟨b,hb,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    change S.project (γ • x) ∈ O
    rw [project_smul]; exact sB hx
  have cov : O ⊆ S.project '' W := by
    have oR : IsOpen (O \ S.project '' W) := by
      refine isOpen_iff_mem_nhds.mpr ?_
      rintro y ⟨yO,yW⟩
      obtain ⟨u,rfl⟩ := S.project_onto y
      obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp oP u yO
      refine mem_of_superset ((S.project_open _ Metric.isOpen_ball).mem_nhds ⟨u,Metric.mem_ball_self hr,rfl⟩) ?_
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨b hx,?_⟩
      rintro ⟨w,hw,e⟩
      obtain ⟨γ,hγ⟩ := (S.project_eq _ _).mp e.symm
      have := move (convex_ball u r).isPreconnected b γ hx (by rw [hγ]; exact hw)
      exact yW ⟨γ • u,this ⟨u,Metric.mem_ball_self hr,rfl⟩,project_smul γ u⟩
    refine cO.subset_left_of_subset_union (S.project_open _ oW) oR disjoint_sdiff_right ?_ ?_
    · intro x hx
      by_cases m : x ∈ S.project '' W
      · exact .inl m
      · exact .inr ⟨hx,m⟩
    · exact ⟨_,hv,v,mem_connectedComponentIn hv,rfl⟩
  obtain ⟨a,ha⟩ := hA.nonempty
  obtain ⟨w,hw,e⟩ := cov (sub ha)
  obtain ⟨γ,hγ⟩ := (S.project_eq _ _).mp e.symm
  exact ⟨γ,move hA.isPreconnected sub γ ha (by rw [hγ]; exact hw)⟩

/-- Finitely many bounded connected sets have translates inside one bounded connected set. -/
theorem join {O : Set S.Point} (oO : IsOpen O) (cO : IsConnected O) {F : Set (Set V)} (fF : F.Finite)
    (good : ∀ A ∈ F, IsConnected A ∧ IsCompact (closure A) ∧ A ⊆ S.project ⁻¹' O) :
    ∃ Z : Set V, IsConnected Z ∧ IsCompact (closure Z) ∧ Z ⊆ S.project ⁻¹' O ∧ ∀ A ∈ F, ∃ γ : S.Δ, (γ • ·) '' A ⊆ Z := by
  obtain ⟨y,hy⟩ := cO.nonempty
  obtain ⟨v,rfl⟩ := S.project_onto y
  set P := S.project ⁻¹' O
  set W := connectedComponentIn P v
  have oP : IsOpen P := oO.preimage S.project_cont
  have oW : IsOpen W := oP.connectedComponentIn
  have vW : v ∈ W := mem_connectedComponentIn hy
  have pW : IsPathConnected W := oW.isConnected_iff_isPathConnected.mp ⟨⟨v,vW⟩,isPreconnected_connectedComponentIn⟩
  have each (A : Set V) (hA : A ∈ F) : ∃ B : Set V, v ∈ B ∧ IsPreconnected B ∧ IsCompact (closure B) ∧ B ⊆ W ∧ ∃ γ : S.Δ, (γ • ·) '' A ⊆ B := by
    obtain ⟨a,b,d⟩ := good A hA
    obtain ⟨γ,hγ⟩ := component_moves oO cO.isPreconnected hy a d
    obtain ⟨x,hx⟩ := a.nonempty
    obtain ⟨q,hq⟩ := pW.joinedIn v vW _ (hγ ⟨x,hx,rfl⟩)
    refine ⟨range q ∪ (γ • ·) '' A,.inl ⟨0,q.source⟩,?_,?_,?_,γ,subset_union_right⟩
    · refine IsPreconnected.union (γ • x) ⟨1,q.target⟩ ⟨x,hx,rfl⟩ (isPreconnected_range q.continuous) ?_
      exact a.isPreconnected.image _ (continuous_const_smul γ).continuousOn
    · rw [closure_union]
      refine IsCompact.union ((isCompact_range q.continuous).closure) ?_
      refine (b.image (continuous_const_smul γ)).of_isClosed_subset isClosed_closure ?_
      exact closure_minimal (image_subset _ subset_closure) (b.image (continuous_const_smul γ)).isClosed
    · refine union_subset ?_ hγ
      rintro _ ⟨t,rfl⟩; exact hq t
  choose! B h1 h2 h3 h4 h5 using each
  refine ⟨{v} ∪ ⋃ A ∈ F, B A,⟨⟨v,.inl rfl⟩,?_⟩,?_,?_,fun A hA => ?_⟩
  · have : {v} ∪ ⋃ A ∈ F, B A = ⋃₀ (insert {v} (B '' F)) := by rw [sUnion_insert,sUnion_image]
    rw [this]
    refine isPreconnected_sUnion v _ ?_ ?_
    · rintro s (rfl|⟨A,hA,rfl⟩)
      · rfl
      · exact h1 A hA
    · rintro s (rfl|⟨A,hA,rfl⟩)
      · exact isPreconnected_singleton
      · exact h2 A hA
  · rw [closure_union,fF.closure_biUnion]
    exact (isCompact_singleton.closure).union (fF.isCompact_biUnion fun A hA => h3 A hA)
  · refine union_subset (singleton_subset_iff.mpr hy) (iUnion₂_subset fun A hA => ?_)
    exact (h4 A hA).trans (connectedComponentIn_subset _ _)
  · obtain ⟨γ,hγ⟩ := h5 A hA
    exact ⟨γ,hγ.trans (subset_union_of_subset_right (subset_biUnion_of_mem hA) _)⟩

/-- The half disc in the coordinates of the plane. -/
def halfPlane (G : Geodesics S l) (i : ℕ) (s δ : ℝ) (b : Bool) : Set V := S.plane.symm '' half G i s δ b

theorem halfPlane_project (i : ℕ) (s δ : ℝ) (b : Bool) : S.project '' halfPlane G i s δ b = S.cls '' half G i s δ b := by
  rw [halfPlane,image_image]
  refine image_congr fun v _ => ?_
  rw [SurfaceGroup.project,S.plane.apply_symm_apply]

theorem halfPlane_good (i : ℕ) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    IsConnected (halfPlane G i s δ b) ∧ IsCompact (closure (halfPlane G i s δ b)) := by
  refine ⟨(half_connected i s hδ b).image _ S.plane.symm.continuous.continuousOn,?_⟩
  have k : IsCompact (S.plane.symm '' ((fun p : V => spot G i (toward b p.1) p.2) '' (Icc 0 δ ×ˢ Icc (s-δ) (s+δ)))) :=
    ((isCompact_Icc.prod isCompact_Icc).image (half_cont i b)).image S.plane.symm.continuous
  refine k.of_isClosed_subset isClosed_closure (closure_minimal ?_ k.isClosed)
  exact image_subset _ (image_subset _ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

namespace Pieces
variable (P : Pieces h H c)

/-- The closure of a piece is covered by finitely many bounded connected sets. -/
theorem covering (E : Embedded G c) {n : ℕ} (hn : n < P.parts.cells.length) :
    ∃ F : Set (Set V), F.Finite ∧ (∀ A ∈ F, IsConnected A ∧ IsCompact (closure A) ∧ A ⊆ S.project ⁻¹' P.piece n) ∧
      P.piece n ⊆ ⋃ A ∈ F, S.project '' A := by
  haveI := h.toClosed.compactSpace
  let Q (T : Set S.Point) : Prop := ∃ F : Set (Set V), F.Finite ∧
    (∀ A ∈ F, IsConnected A ∧ IsCompact (closure A) ∧ A ⊆ S.project ⁻¹' P.piece n) ∧ T ∩ P.piece n ⊆ ⋃ A ∈ F, S.project '' A
  have k : Q (closure (P.piece n)) := by
    refine isClosed_closure.isCompact.induction_on (p := Q) ?_ ?_ ?_ ?_
    · exact ⟨∅,finite_empty,fun _ h => absurd h (not_mem_empty _),by simp⟩
    · rintro s t st ⟨F,a,b,d⟩
      exact ⟨F,a,b,(inter_subset_inter_left _ st).trans d⟩
    · rintro s t ⟨F,a,b,d⟩ ⟨F',a',b',d'⟩
      refine ⟨F ∪ F',a.union a',fun A hA => hA.elim (b A) (b' A),?_⟩
      rw [union_inter_distrib_right,biUnion_union]
      exact union_subset_union d d'
    · intro y hy
      by_cases o : y ∈ P.piece n
      · obtain ⟨v,rfl⟩ := S.project_onto y
        obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp ((P.isOpen n hn).preimage S.project_cont) v o
        refine ⟨S.project '' Metric.ball v r,mem_nhdsWithin_of_mem_nhds
          ((S.project_open _ Metric.isOpen_ball).mem_nhds ⟨v,Metric.mem_ball_self hr,rfl⟩),{Metric.ball v r},finite_singleton _,?_,?_⟩
        · rintro A rfl
          refine ⟨(convex_ball v r).isConnected ⟨v,Metric.mem_ball_self hr⟩,?_,b⟩
          exact (isCompact_closedBall v r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
        · rw [biUnion_singleton]; exact inter_subset_left
      · have off : y ∉ offCut G c := by
          intro q
          obtain ⟨m,hm,ym⟩ := (P.cover y).mp q
          by_cases e : m = n
          · subst e; exact o ym
          · obtain ⟨z,z1,z2⟩ := mem_closure_iff.mp hy _ (P.isOpen m hm) ym
            exact disjoint_left.mp (P.disjoint m hm n hn e) z1 z2
        simp only [offCut,mem_setOf_eq,not_forall,not_not] at off
        obtain ⟨i,hi,s,rfl⟩ := off
        obtain ⟨δ,hδ,small⟩ := box_small h.discrete E hi s
        refine ⟨S.cls '' box G i s δ,mem_nhdsWithin_of_mem_nhds ((S.cls_open _ (box_open i s δ)).mem_nhds ⟨_,box_mem i s hδ,rfl⟩),
          {A | ∃ b, A = halfPlane G i s δ b ∧ banks P.parts i b = n},?_,?_,?_⟩
        · refine (finite_range fun b => halfPlane G i s δ b).subset ?_
          rintro _ ⟨b,rfl,_⟩; exact ⟨b,rfl⟩
        · rintro _ ⟨b,rfl,e⟩
          obtain ⟨g1,g2⟩ := halfPlane_good (G := G) i s hδ b
          refine ⟨g1,g2,?_⟩
          rw [←image_subset_iff,halfPlane_project,←e]
          exact P.half_inside hi hδ small b
        · rintro _ ⟨⟨v,hv,rfl⟩,m⟩
          have offn := (P.cover _).mpr ⟨n,hn,m⟩
          rcases box_split hv with z|⟨b,hb⟩
          · obtain ⟨t,q⟩ := spot_onto G i v
            rw [z,spot_zero] at q
            exact absurd (congrArg S.cls q) (offn i hi t)
          · have e : banks P.parts i b = n := by
              by_contra ne
              exact disjoint_left.mp (P.disjoint _ (bank_valid P.parts hi b) n hn ne) (P.half_inside hi hδ small b ⟨v,hb,rfl⟩) m
            refine mem_biUnion (show halfPlane G i s δ b ∈ _ from ⟨b,rfl,e⟩) ?_
            rw [halfPlane_project]; exact ⟨v,hb,rfl⟩
  obtain ⟨F,a,b,d⟩ := k
  exact ⟨F,a,b,fun x hx => d ⟨subset_closure hx,hx⟩⟩

/-- The lifted piece. -/
theorem zone_exists (E : Embedded G c) {n : ℕ} (hn : n < P.parts.cells.length) : ∃ Z : Set V, IsConnected Z ∧ IsCompact (closure Z) ∧
    Z ⊆ S.project ⁻¹' P.piece n ∧ closure (P.piece n) ⊆ S.project '' closure Z ∧
    ∀ i ∈ c, ∀ b, banks P.parts i b = n → ∃ δ > 0, ∃ γ : S.Δ, (γ • ·) '' halfPlane G i 0 δ b ⊆ Z := by
  haveI := h.toClosed.hausdorff
  obtain ⟨F,fF,good,cov⟩ := P.covering E hn
  have small (i : ℕ) (hi : i ∈ c) := box_small h.discrete E hi 0
  choose! δ hδ sm using small
  let F' : Set (Set V) := {A | ∃ q : ℕ × Bool, q ∈ {q : ℕ × Bool | q.1 ∈ c} ∧ (A = halfPlane G q.1 0 (δ q.1) q.2 ∧ banks P.parts q.1 q.2 = n)}
  have fF' : F'.Finite := by
    have a : {q : ℕ × Bool | q.1 ∈ c}.Finite := by
      refine ((List.finite_toSet c).prod (finite_univ (α := Bool))).subset ?_
      rintro ⟨i,b⟩ hi; exact ⟨hi,mem_univ _⟩
    refine (a.image fun q => halfPlane G q.1 0 (δ q.1) q.2).subset ?_
    rintro _ ⟨q,hq,rfl,_⟩; exact ⟨q,hq,rfl⟩
  obtain ⟨Z,z1,z2,z3,z4⟩ := join (P.isOpen n hn) (P.connected n hn) (fF.union fF') (by
    rintro A (hA|⟨⟨i,b⟩,hi,rfl,e⟩)
    · exact good A hA
    · obtain ⟨g1,g2⟩ := halfPlane_good (G := G) i 0 (hδ i hi) b
      refine ⟨g1,g2,?_⟩
      change halfPlane G i 0 (δ i) b ⊆ _
      rw [←image_subset_iff,halfPlane_project,←e]
      exact P.half_inside hi (hδ i hi) (sm i hi) b)
  refine ⟨Z,z1,z2,z3,?_,fun i hi b e => ?_⟩
  · refine closure_minimal ?_ (z2.image S.project_cont).isClosed
    intro x hx
    obtain ⟨A,hA,a,ha,rfl⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨γ,hγ⟩ := z4 A (.inl hA)
    exact ⟨γ • a,subset_closure (hγ ⟨a,ha,rfl⟩),project_smul γ a⟩
  · obtain ⟨γ,hγ⟩ := z4 (halfPlane G i 0 (δ i) b) (.inr ⟨(i,b),hi,rfl,e⟩)
    exact ⟨δ i,hδ i hi,γ,hγ⟩

#print axioms zone_exists
end Pieces
end
end Klein.Fuchs
