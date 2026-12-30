import NWind

/-! # The cut surface from its pieces
The covering patches and the integer potentials used in the comparison are
constructed from the pieces of the surface. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Pf Pf.Homology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} {c : Primitive.L} {h : GenusThree S} {H : Homology G}

/-- The hyperboloid over the plane. -/
def raise (p : V) : Space := (time p,p)

theorem raise_cont : Continuous raise := SurfaceGroup.time_cont.prodMk continuous_id
theorem raise_upper (p : V) : upper (raise p) := SurfaceGroup.time_upper p
theorem raise_back {p : Space} (hp : upper p) : raise p.2 = p := Prod.ext (time_eq hp) rfl

theorem raise_closure {Z : Set V} (k : IsCompact (closure Z)) : closure (raise '' Z) = raise '' closure Z := by
  refine Subset.antisymm ?_ (image_closure_subset_closure_image raise_cont)
  exact closure_minimal (image_subset _ subset_closure) (k.image raise_cont).isClosed

variable (h) in
theorem raise_project (H : Homology G) (p : V) : H.cycles.proj (H.topology h.discrete).plane.x (raise p) = S.project p :=
  G.proj_eq _ (raise_upper p)

theorem spot_limit (i : ℕ) (b : Bool) (s : ℝ) : Tendsto (fun x => spot G i (toward b x) s) (𝓝[>] 0) (𝓝 (G.lift i s)) := by
  have k : Continuous fun x : ℝ => ((x,s) : V) := continuous_id.prodMk continuous_const
  have a : Continuous fun x : ℝ => spot G i (toward b x) s :=
    Continuous.comp (g := fun p : V => spot G i (toward b p.1) p.2) (f := fun x : ℝ => ((x,s) : V)) (half_cont i b) k
  have z : spot G i (toward b 0) s = G.lift i s := by rw [←spot_zero]; cases b <;> simp [toward]
  rw [←z]
  exact (a.tendsto 0).mono_left nhdsWithin_le_nhds

theorem line_off {j : ℕ} (hj : j ∈ c) {g : S.Δ} {v : Sky} (o : S.cls v ∈ offCut G c) : height G j (g • v) ≠ 0 := by
  intro z
  obtain ⟨t,k⟩ := spot_onto G j (g • v)
  rw [z,spot_zero] at k
  exact o j hj t ((congrArg S.cls k).trans (S.cls_eq.mpr ⟨g,rfl⟩).symm)

namespace Pieces
variable (P : Pieces h H c) (E : Embedded G c)

open Classical in
/-- The lifted pieces in the plane. -/
def sheet (n : ℕ) : Set V := if hn : n < P.parts.cells.length then (P.zone_exists E hn).choose else ∅

theorem sheet_spec {n : ℕ} (hn : n < P.parts.cells.length) : IsConnected (P.sheet E n) ∧ IsCompact (closure (P.sheet E n)) ∧
    P.sheet E n ⊆ S.project ⁻¹' P.piece n ∧ closure (P.piece n) ⊆ S.project '' closure (P.sheet E n) ∧
    ∀ i ∈ c, ∀ b, banks P.parts i b = n → ∃ δ > 0, ∃ γ : S.Δ, (γ • ·) '' halfPlane G i 0 δ b ⊆ P.sheet E n := by
  rw [sheet,dif_pos hn]; exact (P.zone_exists E hn).choose_spec

theorem sheet_closure {n : ℕ} (hn : n < P.parts.cells.length) : S.project '' closure (P.sheet E n) ⊆ closure (P.piece n) := by
  refine (image_closure_subset_closure_image S.project_cont).trans (closure_mono ?_)
  exact image_subset_iff.mpr (P.sheet_spec E hn).2.2.1

theorem closures (y : S.Point) : ∃ n < P.parts.cells.length, y ∈ closure (P.piece n) := by
  by_cases o : y ∈ offCut G c
  · obtain ⟨n,hn,k⟩ := (P.cover y).mp o
    exact ⟨n,hn,subset_closure k⟩
  · simp only [offCut,mem_setOf_eq,not_forall,not_not] at o
    obtain ⟨i,hi,t,rfl⟩ := o
    refine ⟨banks P.parts i false,bank_valid P.parts hi false,?_⟩
    exact mem_closure_of_tendsto ((S.cls_cont.tendsto _).comp (spot_limit i false t)) (P.bank i hi false t)

/-- The covering patches. -/
def patches : Patches (H.topology h.discrete).plane P.parts where
  zone n := raise '' P.sheet E n
  connected n hn := (P.sheet_spec E hn).1.image _ raise_cont.continuousOn
  compact n hn := by
    rw [raise_closure (P.sheet_spec E hn).2.1]; exact (P.sheet_spec E hn).2.1.image raise_cont
  sheet n hn := by
    rw [raise_closure (P.sheet_spec E hn).2.1]
    rintro _ ⟨p,_,rfl⟩; exact raise_upper p
  cover y := by
    obtain ⟨n,hn,k⟩ := P.closures y
    obtain ⟨p,hp,e⟩ := (P.sheet_spec E hn).2.2.2.1 k
    refine ⟨n,hn,raise p,?_,(raise_project h H p).trans e⟩
    rw [raise_closure (P.sheet_spec E hn).2.1]; exact ⟨p,hp,rfl⟩
  overlap n hn m hm ne y hy hz := by
    have k {n : ℕ} (hn : n < P.parts.cells.length)
        (hy : y ∈ H.cycles.proj (H.topology h.discrete).plane.x '' closure (raise '' P.sheet E n)) : y ∈ closure (P.piece n) := by
      rw [raise_closure (P.sheet_spec E hn).2.1] at hy
      obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hy
      rw [raise_project h H]; exact P.sheet_closure E hn ⟨p,hp,rfl⟩
    exact P.common E hn hm ne (k hn hy) (k hm hz)

/-- No line of a curve of the system crosses a lifted piece. -/
theorem flat {n : ℕ} (hn : n < P.parts.cells.length) {j : ℕ} (hj : j ∈ c) {p q : V} (hp : p ∈ P.sheet E n) (hq : q ∈ P.sheet E n) :
    climb G j (S.plane p) (S.plane q) = 0 := by
  obtain ⟨z1,_,z3,_⟩ := P.sheet_spec E hn
  rw [climb]
  refine (finsum_congr fun L => ?_).trans finsum_zero
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
  refine sub_eq_zero.mpr (right_constant (z1.isPreconnected.image _ S.plane.continuous.continuousOn) ?_ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩)
  rintro _ ⟨r,hr,rfl⟩
  exact line_off hj ((P.cover _).mpr ⟨n,hn,z3 hr⟩)

/-- Crossing from a curve to its side. -/
theorem step_off {i j : ℕ} (hi : i ∈ c) (hj : j ∈ c) (E : Embedded G c) (b : Bool) {x : ℝ} (hx : 0 < x)
    (o : ∀ y ∈ Ioc 0 x, S.cls (spot G i (toward b y) 0) ∈ offCut G c) :
    climb G j (spot G i (toward b x) 0) (G.lift i 0) = offset i b j := by
  classical
  have z0 : spot G i (toward b 0) 0 = G.lift i 0 := by rw [←spot_zero]; cases b <;> simp [toward]
  have co : Continuous fun y : ℝ => spot G i (toward b y) 0 := by
    have k : Continuous fun x : ℝ => ((x,0) : V) := continuous_id.prodMk continuous_const
    exact Continuous.comp (g := fun p : V => spot G i (toward b p.1) p.2) (f := fun x : ℝ => ((x,0) : V)) (half_cont i b) k
  have same (γ : S.Δ) (n0 : height G j (γ⁻¹ • G.lift i 0) ≠ 0) :
      right G j (spot G i (toward b x) 0) (γ : Lines G j)-right G j (G.lift i 0) (γ : Lines G j) = 0 := by
    refine sub_eq_zero.mpr (right_constant ((isPreconnected_Icc (a := (0:ℝ)) (b := x)).image _ co.continuousOn) ?_
      ⟨x,⟨hx.le,le_rfl⟩,rfl⟩ ⟨0,⟨le_rfl,hx.le⟩,z0⟩)
    rintro _ ⟨y,hy,rfl⟩
    rcases hy.1.eq_or_lt with rfl|p
    · change height G j (γ⁻¹ • spot G i (toward b 0) 0) ≠ 0
      rw [z0]; exact n0
    · exact line_off hj (o y ⟨p,hy.2⟩)
  by_cases ij : i = j
  · subst ij
    rw [climb,finsum_eq_single _ (((1 : S.Δ) : Lines G i))]
    · rw [right_mk,right_mk,inv_one,one_smul,one_smul,height_spot,←spot_zero,height_spot]
      cases b <;> simp [toward,offset,hx,hx.le]
    · intro L hL
      obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
      refine same γ fun z => hL ?_
      obtain ⟨_,n,e⟩ := foot_same E hi hj γ⁻¹ 0 z
      refine QuotientGroup.eq.mpr ⟨n,?_⟩
      change G.axis i^n = γ⁻¹*1
      rw [mul_one,e]
  · rw [climb]
    refine (finsum_congr fun L => ?_).trans (finsum_zero.trans ?_)
    · obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
      exact same γ fun z => ij (foot_same E hi hj γ⁻¹ 0 z).1
    · simp [offset,ij]

/-- The lifts of the base points of the curves on the lifted pieces. -/
theorem corner {i : ℕ} (hi : i ∈ c) (b : Bool) : ∃ γ : S.Δ,
    S.plane.symm (γ • G.lift i 0) ∈ closure (P.sheet E (banks P.parts i b)) ∧
    ∃ p ∈ P.sheet E (banks P.parts i b), ∀ j ∈ c, climb G j (S.plane p) (γ • G.lift i 0) = offset i b j := by
  have hn := bank_valid P.parts hi b
  obtain ⟨_,_,z3,_,z5⟩ := P.sheet_spec E hn
  obtain ⟨δ,hδ,γ,hγ⟩ := z5 i hi b rfl
  have mem {x : ℝ} (hx : x ∈ Ioo 0 δ) : S.plane.symm (γ • spot G i (toward b x) 0) ∈ P.sheet E (banks P.parts i b) := by
    refine hγ ⟨S.plane.symm (spot G i (toward b x) 0),⟨_,⟨(x,0),⟨hx,show (0:ℝ) ∈ Ioo (0-δ) (0+δ) from ⟨by linarith,by linarith⟩⟩,rfl⟩,rfl⟩,?_⟩
    apply S.plane.injective
    change S.plane (γ • S.plane.symm _) = _
    rw [S.plane_smul,S.plane.apply_symm_apply,S.plane.apply_symm_apply]
  refine ⟨γ,?_,S.plane.symm (γ • spot G i (toward b (δ/2)) 0),mem ⟨by linarith,by linarith⟩,fun j hj => ?_⟩
  · have t := (((S.plane.symm.continuous.comp (continuous_const_smul γ)).tendsto _).comp (spot_limit (G := G) i b 0))
    refine mem_closure_of_tendsto t ?_
    have k : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    exact k.mono fun x hx => mem hx
  · rw [S.plane.apply_symm_apply,climb_smul]
    refine step_off hi hj E b (by linarith) fun y hy => ?_
    refine (P.cover _).mpr ⟨_,hn,?_⟩
    have a : S.project (S.plane.symm (γ • spot G i (toward b y) 0)) ∈ P.piece (banks P.parts i b) := z3 (mem (x := y) ⟨hy.1,by linarith [hy.2]⟩)
    rw [SurfaceGroup.project,S.plane.apply_symm_apply] at a
    have e : S.cls (γ • spot G i (toward b y) 0) = S.cls (spot G i (toward b y) 0) := (S.cls_eq.mpr ⟨γ,rfl⟩).symm
    rwa [e] at a

open Classical in
/-- The integer potentials. -/
def potentials : Potentials (P.patches E) where
  H j p := climb G j (S.plane p.2) (S.plane 0)
  action j hj γ p hp hq := by
    have e : S.plane (H.cycles.act (H.topology h.discrete).plane.x γ p).2 = (show S.Δ from γ) • S.plane p.2 := by
      apply S.plane.symm.injective
      rw [S.plane.symm_apply_apply]
      change ((S.F _).symm (γ.val (S.F _ p))).2 = ((S.F _).symm (γ.val (S.F _ (raise p.2)))).2
      rw [raise_back hp]; rfl
    rw [e,←climb_add h.discrete j _ (S.plane p.2),climb_homology h.discrete H E hj,add_comm]
    rfl
  locally j hj n hn := by
    obtain ⟨p,hp⟩ := (P.sheet_spec E hn).1.nonempty
    refine (continuousOn_const (c := climb G j (S.plane p) (S.plane 0))).congr ?_
    rintro _ ⟨q,hq,rfl⟩
    change climb G j (S.plane q) _ = _
    rw [←climb_add h.discrete j _ (S.plane p),P.flat E hn hj hq hp,zero_add]
  lift i b := if hi : i ∈ c then raise (S.plane.symm ((P.corner E hi b).choose • G.lift i 0)) else 0
  bank i hi b := by
    rw [dif_pos hi]
    change _ ∈ closure (raise '' _)
    rw [raise_closure (P.sheet_spec E (bank_valid P.parts hi b)).2.1]
    exact ⟨_,(P.corner E hi b).choose_spec.1,rfl⟩
  point i hi b := by
    rw [dif_pos hi,raise_project h H]
    change S.cls (S.plane (S.plane.symm _)) = S.cls _
    rw [S.plane.apply_symm_apply]; exact (S.cls_eq.mpr ⟨_,rfl⟩).symm
  trace i hi b j hj := by
    rw [dif_pos hi]
    obtain ⟨p,hp,k⟩ := (P.corner E hi b).choose_spec.2
    set γ := (P.corner E hi b).choose
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨q,hq,rfl⟩ := hx
    change climb G j (S.plane (S.plane.symm _)) _+_ = climb G j (S.plane q) _
    rw [S.plane.apply_symm_apply,←climb_add h.discrete j (S.plane q) (S.plane p),P.flat E (bank_valid P.parts hi b) hj hq hp,
      ←climb_add h.discrete j (S.plane p) (γ • G.lift i 0),k j hj]
    ring

/-- The cut surface used in the comparison. -/
def cutSurface (n : c.Nodup) : CutSurface h H c where
  parts := P.parts
  patches := P.patches E
  potentials := P.potentials E
  normal hc hf := P.normals E n hc hf.choose_spec

#print axioms cutSurface
end Pieces
end
end Klein.Fuchs
