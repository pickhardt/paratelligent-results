import NSymmetry
import NFrame
import VUniformization

/-! # The deck group of the quartic in the half-plane
The principal group is a group of real matrices of determinant one. Its trace
bound is the systole of the quartic, so each conjugate satisfies the hypotheses
on a lift except for the area law. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set
open Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

theorem integers_add {x y : ℝ} (hx : x ∈ KSV.integers) (hy : y ∈ KSV.integers) : x+y ∈ KSV.integers := by
  obtain ⟨a,b,c,rfl⟩ := hx
  obtain ⟨a',b',c',rfl⟩ := hy
  exact ⟨a+a',b+b',c+c',by push_cast; ring⟩

theorem order_add {r s : SplitMatrix} (hr : r ∈ KSV.order) (hs : s ∈ KSV.order) : r+s ∈ KSV.order := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hr
  obtain ⟨a',ha',b',hb',c',hc',d',hd',rfl⟩ := hs
  exact ⟨_,integers_add ha ha',_,integers_add hb hb',_,integers_add hc hc',_,integers_add hd hd',
    by rw [←map_add]; rfl⟩

theorem order_mul {r s : SplitMatrix} (hr : r ∈ KSV.order) (hs : s ∈ KSV.order) : r*s ∈ KSV.order := by
  obtain ⟨q,rfl⟩ := KSV.listed hr
  obtain ⟨p,rfl⟩ := KSV.listed hs
  rw [←realMatrix_mul]; exact KSV.integral _

theorem order_scalar {x : ℝ} (hx : x ∈ KSV.integers) : x • (1 : SplitMatrix) ∈ KSV.order := by
  have z : (0:ℝ) ∈ KSV.integers := ⟨0,0,0,by simp⟩
  exact ⟨x,hx,0,z,0,z,0,z,by rw [←realSplit_one,←map_smul]; congr 1; ext <;> simp⟩

theorem order_smul {x : ℝ} (hx : x ∈ KSV.integers) {r : SplitMatrix} (hr : r ∈ KSV.order) :
    x • r ∈ KSV.order := by
  have h := order_mul (order_scalar hx) hr
  rwa [Matrix.smul_mul,one_mul] at h

theorem level_integer : (2-Hurwitz.eta) ∈ KSV.integers := ⟨2,-1,0,by push_cast; ring⟩

theorem matrix_trace (q : Hurwitz) : (realMatrix q) 0 0+(realMatrix q) 1 1 = q.trace Hurwitz.eta := by
  rw [realMatrix_entries]; simp [Hurwitz.alpha]

theorem order_trace {r : SplitMatrix} (hr : r ∈ KSV.order) : r 0 0+r 1 1 ∈ KSV.integers := by
  obtain ⟨q,rfl⟩ := KSV.listed hr
  rw [matrix_trace]
  have t : (-1:ℝ) ∈ KSV.integers := ⟨-1,0,0,by simp⟩
  obtain ⟨a,b,c,h⟩ := (q.ia.add q.ia).add (q.ic.add ((KSV.represent t).choose_spec.1.mul (Hurwitz.integral_t.mul q.id)))
  refine ⟨a,b,c,?_⟩
  have k := h _ Hurwitz.eta_spec.1
  have e := (KSV.represent t).choose_spec.2
  rw [←k]
  simp only [Pi.add_apply,Pi.mul_apply] at *
  rw [e,Hurwitz.trace]; ring

theorem adjugate_eq (r : SplitMatrix) : r.adjugate = (r 0 0+r 1 1) • (1 : SplitMatrix)+(-1:ℝ) • r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- The principal group as a subgroup of SL(2,ℝ). -/
def principal : Subgroup SL(2,ℝ) where
  carrier := {g | g.val ∈ KSV.level}
  one_mem' := ⟨by simp,0,by
    have z : (0:ℝ) ∈ KSV.integers := ⟨0,0,0,by simp⟩
    simpa using order_scalar z,by simp⟩
  mul_mem' := by
    rintro a b ⟨_,r,hr,ha⟩ ⟨_,s,hs,hb⟩
    refine ⟨(a*b).property,r+s+(2-Hurwitz.eta) • (r*s),
      order_add (order_add hr hs) (order_smul level_integer (order_mul hr hs)),?_⟩
    change a.val*b.val = _
    rw [ha,hb]
    simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    abel
  inv_mem' := by
    rintro a ⟨_,r,hr,ha⟩
    have n : (-1:ℝ) ∈ KSV.integers := ⟨-1,0,0,by simp⟩
    refine ⟨(a⁻¹).property,r.adjugate,by
      rw [adjugate_eq]
      exact order_add (order_scalar (order_trace hr)) (order_smul n hr),?_⟩
    change a.val.adjugate = _
    rw [ha,adjugate_eq,adjugate_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem act_frac (g : SL(2,ℝ)) (z : ℍ) : ((g • z : ℍ) : ℂ) = realFrac g.val z :=
  by rw [UpperHalfPlane.specialLinearGroup_apply]; rfl

/-- The systole of the quartic: a deck transformation moving a point has a long axis. -/
theorem principal_trace {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) {g : SL(2,ℝ)} (h : g ∈ principal) :
    (g = 1 ∨ g = -1) ∨ 2*cosh (L/2) ≤ |g 0 0+g 1 1| := by
  obtain ⟨q,n,e⟩ := (KSV.exact_level g.val).mp h
  obtain ⟨f,hf⟩ := q.principal.represented Hurwitz.split_place n
  by_cases t : f.origin ≠ 0 ∨ f.phase ≠ 1
  · right
    have k := Standard.deck_systole (s := L/8) ref.polygon ⟨q,hf⟩ t
    rw [q.principal.at_split Hurwitz.split_place hf,←matrix_trace,e,show 4*(L/8) = L/2 by ring] at k
    have s : (2*cosh (L/2))^2 ≤ |g 0 0+g 1 1|^2 := by
      rw [sq_abs]
      linarith only [k]
    exact le_of_sq_le_sq s (abs_nonneg _)
  · left
    push_neg at t
    obtain ⟨_,ho,hp⟩ := hf
    rw [t.1] at ho; rw [t.2] at hp
    have a0 : q.principal.alpha Hurwitz.eta ≠ 0 := by
      intro z; rw [z] at hp; simp at hp
    have b0 : q.principal.beta Hurwitz.eta = 0 := by
      rcases div_eq_zero_iff.mp ho.symm with z|z
      · exact z
      · exact absurd ((map_eq_zero _).mp z) a0
    have im : (q.principal.alpha Hurwitz.eta).im = 0 := by
      have k := (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr a0)).mp hp
      have i := congrArg Complex.im k
      simp at i; linarith
    have m : g.val = !![(q.principal.alpha Hurwitz.eta).re,0;0,(q.principal.alpha Hurwitz.eta).re] := by
      rw [←e,realMatrix_entries,b0,im]; simp
    have d := g.property
    rw [m,Matrix.det_fin_two] at d
    simp at d
    rcases mul_self_eq_one_iff.mp d with r|r
    · left; apply Subtype.ext; rw [m,r]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · right; apply Subtype.ext; rw [m,r]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The principal group together with minus one, which acts trivially. -/
def signed : Subgroup SL(2,ℝ) where
  carrier := {g | g ∈ principal ∨ -g ∈ principal}
  one_mem' := Or.inl principal.one_mem
  mul_mem' := by
    rintro a b (ha|ha) (hb|hb)
    · exact Or.inl (principal.mul_mem ha hb)
    · right; simpa using principal.mul_mem ha hb
    · right; simpa using principal.mul_mem ha hb
    · left; simpa using principal.mul_mem ha hb
  inv_mem' := by
    rintro a (ha|ha)
    · exact Or.inl (principal.inv_mem ha)
    · right
      have h := principal.inv_mem ha
      have e : (-a)⁻¹ = -a⁻¹ := inv_eq_of_mul_eq_one_right (by simp)
      rwa [e] at h

theorem neg_act (g : SL(2,ℝ)) (z : ℍ) : (-g) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [act_frac,act_frac]
  simp only [realFrac,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Complex.ofReal_neg]
  rw [neg_mul,neg_mul,←neg_add,←neg_add,neg_div_neg_eq]

theorem signed_trace {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) {g : SL(2,ℝ)} (h : g ∈ signed) :
    (g = 1 ∨ g = -1) ∨ 2*cosh (L/2) ≤ |g 0 0+g 1 1| := by
  rcases h with h|h
  · exact principal_trace ref h
  · rcases principal_trace ref h with (e|e)|e
    · left; right; rw [←neg_neg g,e]
    · left; left; rw [←neg_neg g,e,neg_neg]
    · right
      refine e.trans_eq ?_
      change |-(g.val 0 0)+-(g.val 1 1)| = |g.val 0 0+g.val 1 1|
      rw [←neg_add,abs_neg]

/-- The conjugate of the deck group by B. -/
def deck (B : SL(2,ℝ)) : Subgroup SL(2,ℝ) := signed.comap (MulAut.conj B).toMonoidHom

theorem deck_mem {B g : SL(2,ℝ)} : g ∈ deck B ↔ B*g*B⁻¹ ∈ signed := Iff.rfl

theorem deck_systolic {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) (B : SL(2,ℝ)) : Systolic (deck B) := by
  intro g hg
  have tr : (B*g*B⁻¹) 0 0+(B*g*B⁻¹) 1 1 = g 0 0+g 1 1 := by
    have h := Matrix.trace_mul_cycle B.val g.val (B⁻¹).val
    have i : (B⁻¹).val*B.val = 1 := by
      have := congrArg Subtype.val (inv_mul_cancel B); exact this
    rw [i,one_mul] at h
    simpa [Matrix.trace_fin_two] using h
  rcases signed_trace ref hg with h|h
  · left
    have c : g = 1 ∨ g = -1 := by
      rcases h with e|e
      · left
        have := congrArg (fun x => B⁻¹*x*B) e
        simpa [mul_assoc] using this
      · right
        have := congrArg (fun x => B⁻¹*x*B) e
        simpa [mul_assoc] using this
    intro w
    rcases c with rfl|rfl
    · exact one_smul _ w
    · apply UpperHalfPlane.ext
      rw [act_frac]; simp [realFrac]
  · right
    change _ ≤ |(B*g*B⁻¹) 0 0+(B*g*B⁻¹) 1 1| at h
    rw [tr] at h
    refine le_trans ?_ h
    have b := ref.bounds.1
    have k : cosh (3.92932/2) ≤ cosh (L/2) := by
      apply cosh_le_cosh.mpr
      rw [abs_of_nonneg (by norm_num),abs_of_nonneg (by linarith)]
      linarith
    linarith

variable (u : UpperUniformization)

/-- The covering of the quartic, precomposed with an isometry. -/
def cover (B : SL(2,ℝ)) (z : ℍ) : KleinCurve := u.p ((B • z : ℍ) : ℂ)

theorem cover_fiber (B : SL(2,ℝ)) (z w : ℍ) (h : cover u B z = cover u B w) :
    ∃ g ∈ deck B, g • z = w := by
  obtain ⟨m,hm,e⟩ := (u.exact_periods (B • z).im_pos (B • w).im_pos).mp h
  rw [KSV.same] at hm
  let g : SL(2,ℝ) := ⟨m,hm.1⟩
  refine ⟨B⁻¹*g*B,?_,?_⟩
  · rw [deck_mem]
    have : B*(B⁻¹*g*B)*B⁻¹ = g := by simp [mul_assoc]
    rw [this]; exact Or.inl hm
  · have k : g • (B • z) = B • w := UpperHalfPlane.ext ((act_frac g _).trans e)
    rw [mul_assoc,mul_smul,mul_smul,k,inv_smul_smul]

theorem cover_deck (B : SL(2,ℝ)) {g : SL(2,ℝ)} (h : g ∈ deck B) (z : ℍ) : cover u B (g • z) = cover u B z := by
  have key (k : SL(2,ℝ)) (hk : k ∈ principal) (w : ℍ) : u.p ((k • w : ℍ) : ℂ) = u.p w := by
    refine ((u.exact_periods w.im_pos (k • w).im_pos).mpr ⟨k.val,?_,(act_frac k w).symm⟩).symm
    rw [KSV.same]; exact hk
  have e : B • (g • z) = (B*g*B⁻¹) • (B • z) := by simp [←mul_smul,mul_assoc]
  unfold cover
  rw [e]
  rcases h with h|h
  · exact key _ h _
  · rw [←neg_act]; exact key _ h _

#print axioms deck_systolic
#print axioms cover_fiber
end
end Klein.Core.Cylinder
