import URealized
import VFace

/-! # The gluing of the standard 336 chambers

The source quotient is specified by the three edge crossings. Compactness,
area comparison and folding supply the reverse implication in the fiber
criterion, including at vertices. No spectral data are needed. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000
open Hurwitz DeckFrame _root_.Metric ComplexTest

attribute [local instance] EdgeModel.finite

def seams : Setoid Faces where
  r p q := p.2.val = q.2.val ∧ Star p.2.val p.1 q.1
  iseqv := by
    constructor
    · intro x
      exact ⟨rfl,Relation.EqvGen.refl _⟩
    · rintro p q ⟨e,h⟩
      refine ⟨e.symm,?_⟩
      rw [←e]
      exact Relation.EqvGen.symm _ _ h
    · rintro p q r ⟨e,h⟩ ⟨f,k⟩
      rw [←e] at k
      exact ⟨e.trans f,Relation.EqvGen.trans _ _ _ h k⟩

abbrev Surface := Quotient seams

def surfacePoint (e : EdgeModel) (p : Faces) := e.disk.mapDisk (place p.1 p.2.val)

def position (x : Faces) := place x.1 x.2.val

theorem pos_in (x : Faces) : ‖position x‖ < 1 := place_in _ x.2.property.1

theorem full {z : ℂ} (hz : ‖z‖ < 1) : ∃ x : Faces, Related gamma (position x) z := by
  obtain ⟨t,m,i,h⟩ := place_cover hz
  exact ⟨(i,⟨t,m⟩),h⟩

theorem coord_cont : Continuous (fun x : Faces => x.2.val) :=
  continuous_subtype_val.comp continuous_snd

theorem pos_cont : Continuous position := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : ∀ᶠ y in 𝓝 x, y.1 = x.1 :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({x.1} : Set Symmetry.G)).mem_nhds (Set.mem_singleton _))
  have w := (place_cont x.1).comp_continuous coord_cont
    (fun y => by simpa [mem_ball] using y.2.property.1)
  apply (w.continuousAt (x:=x)).congr_of_eventuallyEq
  filter_upwards [h] with y e
  simp [position,e]

variable (u : EdgeModel)

theorem point_cont : Continuous (surfacePoint u) :=
  u.disk.map_cont.comp_continuous pos_cont (fun x => by simpa [mem_ball] using pos_in x)

theorem onto : Function.Surjective (surfacePoint u) := by
  have e : Set.range (surfacePoint u) = u.disk.mapDisk '' ball 0 1 := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨position x,by simpa [mem_ball] using pos_in x,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
      obtain ⟨y,hy⟩ := full hx'
      exact ⟨y,u.metric.invariant _ _ (pos_in y) hx' hy⟩
  have h : IsClopen (Set.range (surfacePoint u)) :=
    ⟨(isCompact_range (point_cont u)).isClosed,by rw [e]; exact u.disk.open_image _ isOpen_ball (Set.Subset.refl _)⟩
  obtain ⟨x,_⟩ := full (z:=0) (by simp)
  exact Set.range_eq_univ.mp (Components.whole h ⟨_,x,rfl⟩)

theorem one_face (i : Symmetry.G) (E : Set Faces) (h : IsCompact E) (l : ∀ x ∈ E, x.1 = i) :
    u.area (surfacePoint u '' E) ≤ μ E := by
  let b := (item i).sign
  let f := (lifts i).comp (Layout.turned Hurwitz.shift b)
  let p := fun z => u.disk.mapDisk (f.atZ (direct b z))
  have eq (z : ℂ) (hz : ‖z‖ < 1) : p z = u.disk.mapDisk (place i z) := by
    rw [as_motion i hz]
  have cf : ContinuousOn p (ball 0 1) := by
    refine (u.disk.map_cont.comp (place_cont i) ?_).congr ?_
    · intro z hz
      simpa [mem_ball] using place_in i (z:=z) (by simpa [mem_ball] using hz)
    · exact fun z hz => eq z (by simpa [mem_ball] using hz)
  have same : surfacePoint u '' E = p '' ((fun x : Faces => x.2.val) '' E) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro x hx
    change u.disk.mapDisk (place x.1 x.2.val) = p x.2.val
    rw [l x hx,eq _ x.2.property.1]
  rw [same,←face_area i E h l]
  apply (u.local_area f b).bound cf _ (h.image coord_cont)
  rintro _ ⟨x,_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact sector_bound x.2.property

theorem bound (E : Set Faces) (h : IsCompact E) : u.area (surfacePoint u '' E) ≤ μ E := by
  let e := fun i : Symmetry.G => E ∩ {x | x.1 = i}
  have eq : ⋃ i, e i = E := by ext x; simp [e]
  have compact (i) : IsCompact (e i) :=
    h.inter_right (isClosed_eq (continuous_fst : Continuous (fun x : Faces => x.1)) continuous_const)
  have disj : Pairwise (Function.onFun Disjoint e) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun _ hx hy => ne (hx.2.symm.trans hy.2))
  calc
    u.area (surfacePoint u '' E) = u.area (⋃ i, surfacePoint u '' e i) := by rw [← Set.image_iUnion,eq]
    _ ≤ ∑' i, u.area (surfacePoint u '' e i) := measure_iUnion_le _
    _ ≤ ∑' i, μ (e i) := ENNReal.tsum_le_tsum
      (fun i => one_face u i _ (compact i) (fun _ hx => hx.2))
    _ = μ E := by rw [← measure_iUnion disj (fun i => (compact i).isClosed.measurableSet),eq]

/-- Around a seam, allow precisely the faces in the incident star. -/
def strip (x : Faces) (V : Set ℂ) : Set Faces :=
  ((fun t : Faces => t.1) ⁻¹' {j | Star x.2.val x.1 j}) ∩
    ((fun t : Faces => t.2.val) ⁻¹' V)

theorem strip_open (x : Faces) {V : Set ℂ} (o : IsOpen V) : IsOpen (strip x V) :=
  ((isOpen_discrete _).preimage (continuous_fst : Continuous (fun x : Faces => x.1))).inter (o.preimage coord_cont)

theorem strip_nhds (x : Faces) {V : Set ℂ} (h : V ∈ 𝓝 (x.2.val)) :
    surfacePoint u '' strip x V ∈ 𝓝 (surfacePoint u x) := by
  have reach : ∀ᶠ y in 𝓝 (position x), ‖y‖ < 1 ∧ u.disk.mapDisk y ∈ surfacePoint u '' strip x V := by
    have sm : ball (0:ℂ) 1 ∈ 𝓝 (position x) := isOpen_ball.mem_nhds (by simpa [mem_ball] using pos_in x)
    filter_upwards [sm,fold_near (x.2.property) (x.1) V h] with y hy e
    obtain ⟨j,l,t,⟨m,v⟩,k⟩ := e
    have n : ‖y‖ < 1 := by simpa [mem_ball] using hy
    exact ⟨n,(j,⟨t,m⟩),⟨l,v⟩,u.metric.invariant _ _ (place_in j m.1) n k⟩
  obtain ⟨W,s,o,m⟩ := _root_.mem_nhds_iff.mp reach
  have sub : W ⊆ ball (0:ℂ) 1 := fun y hy => by simpa [mem_ball] using (s hy).1
  refine Filter.mem_of_superset ((u.disk.open_image W o sub).mem_nhds ⟨_,m,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (s hy).2

theorem common {x y : Faces} (e : surfacePoint u x = surfacePoint u y) (U V : Set ℂ)
    (o : IsOpen U) (p : IsOpen V) (h : x.2.val ∈ U) (k : y.2.val ∈ V) :
    ((strip x U) ∩ (strip y V)).Nonempty := by
  by_contra empty
  have d : Disjoint (strip x U) (strip y V) :=
    Set.disjoint_left.mpr (fun t m n => empty ⟨t,m,n⟩)
  have mass_eq : u.area Set.univ = μ Set.univ :=
    (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (u.mass.trans mass.symm)
  have q := no_overlap μ u.area (surfacePoint u) (point_cont u) (onto u) mass_eq (bound u)
    _ _ (strip_open x o) (strip_open y p) d
  have v := strip_nhds u y (p.mem_nhds k)
  rw [←e] at v
  obtain ⟨W,s,r,m⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem (strip_nhds u x (o.mem_nhds h)) v)
  exact u.disk.positive u.area u.local_area (pos_in x) W r m (measure_mono_null s q)

theorem glued_iff (x y : Faces) : surfacePoint u x = surfacePoint u y ↔
    x.2.val = y.2.val ∧ Star (x.2.val) (x.1) (y.1) := by
  constructor
  · intro e
    have eq : x.2.val = y.2.val := by
      by_contra ne
      obtain ⟨U,V,o,p,h,k,d⟩ := t2_separation ne
      obtain ⟨w,l,r⟩ := common u e U V o p h k
      exact Set.disjoint_left.mp d l.2 r.2
    obtain ⟨w,l,r⟩ := common u e _ _ isOpen_univ isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
    have m : Star (x.2.val) (y.1) (w.1) := by rw [eq]; exact r.1
    exact ⟨eq,Relation.EqvGen.trans _ _ _ l.1 (Relation.EqvGen.symm _ _ m)⟩
  · rintro ⟨e,s⟩
    apply u.metric.invariant _ _ (pos_in x) (pos_in y)
    unfold position
    rw [←e]
    exact star_sound x.2.property.1 s

theorem ker : seams = Setoid.ker (surfacePoint u) := by
  apply Setoid.ext
  intro p q
  exact (glued_iff u p q).symm

theorem identify (e : EdgeModel) :
    ∃ H : Quotient seams ≃ₜ KleinCurve, ∀ p : Faces, H (Quotient.mk seams p) = surfacePoint e p := by
  have h := point_cont e
  have qm := h.isClosedMap.isQuotientMap h (onto e)
  have t : ∀ r : Setoid Faces, r = Setoid.ker (surfacePoint e) →
      ∃ H : Quotient r ≃ₜ KleinCurve, ∀ p, H (Quotient.mk r p) = surfacePoint e p := by
    rintro _ rfl
    exact ⟨Topology.IsQuotientMap.homeomorph (f:=⟨surfacePoint e,h⟩) qm,fun _ => rfl⟩
  exact t seams (ker e)

/-- Folding reduces equality of arbitrary disk points on the curve to
the seam criterion. In particular no extra periods are possible. -/
theorem fibers {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    u.disk.mapDisk x = u.disk.mapDisk y ↔ Related gamma x y := by
  refine ⟨?_,u.metric.invariant _ _ hx hy⟩
  intro e
  obtain ⟨p,l⟩ := full hx
  obtain ⟨q,r⟩ := full hy
  have h : surfacePoint u p = surfacePoint u q :=
    (u.metric.invariant _ _ (pos_in p) hx l).trans
      (e.trans (u.metric.invariant _ _ (pos_in q) hy r).symm)
  obtain ⟨eq,s⟩ := (glued_iff u p q).mp h
  have mid : Related gamma (position p) (position q) := by
    unfold position
    rw [←eq]
    exact star_sound p.2.property.1 s
  exact orbit_trans hx (orbit_symm (pos_in p) l) (orbit_trans (pos_in p) mid r)

def projection (u : EdgeModel) : Projection where
  disk := u.disk
  fibers := fun _ _ hx hy => (u.disk.eq_iff hx hy).symm.trans (Standard.fibers u hx hy)

#print axioms identify
#print axioms projection
end
end Klein.Stability.Tiles.Triangulation.Standard
