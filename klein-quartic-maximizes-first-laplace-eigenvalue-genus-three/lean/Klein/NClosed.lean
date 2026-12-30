import NSystole
import NEigen
import NHolonomy

/-! # The quartic as a closed surface
The group of the quartic is discrete and cocompact, and each of its nontrivial elements
is a translation. So the Dirichlet form is defined on its quotient, and
the first eigenvalue of the glued model is that of the quotient. -/
namespace Klein.Order
open Set Metric Topology Matrix
open Klein.Fuchs Klein.Primitive Klein.Primitive.Lifted Klein.Pants.Weave.Paving
open Stability.Tiles.Triangulation (SplitMatrix)
open Klein.Hexagonal (UnitVector act coord3 ofSky coord3_inj coord3_upper flatten proj_eq quartic_free)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### Discreteness -/

theorem ofSky_cont : Continuous ofSky := by
  have c : Continuous fun s : Sky => flatten.symm (s.val.2.1,s.val.2.2) :=
    flatten.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).fst.prodMk (continuous_snd.comp continuous_subtype_val).snd)
  exact c.congr fun s => flatten.symm_apply_apply (ofSky s)

def move (γ : quartic.Δ) : UnitVector ≃ᵢ UnitVector := act (quartic.lorentz _ γ.property)
theorem move_coord (γ : quartic.Δ) (q : UnitVector) : coord3 (move γ q) = γ.val (coord3 q) := rfl

theorem move_far {γ δ : quartic.Δ} (n : γ ≠ δ) (q : UnitVector) : 8*Klein.Hexagonal.scale ≤ dist (move γ q) (move δ q) := by
  have e : Klein.Hexagonal.proj quartic (move γ q) = Klein.Hexagonal.proj quartic (move δ q) :=
    (Klein.Hexagonal.proj_act γ q).trans (Klein.Hexagonal.proj_act δ q).symm
  rcases quartic_gap _ _ e with h|h
  · exfalso; apply n
    have k : γ.val (coord3 q) = δ.val (coord3 q) := congrArg coord3 h
    have := quartic_free (δ⁻¹*γ) q (by
      change δ.val.symm (γ.val (coord3 q)) = _
      rw [k,ContinuousLinearEquiv.symm_apply_apply])
    exact (inv_mul_eq_one.mp this).symm
  · have two : 2*Real.cosh (4*Klein.Hexagonal.scale)^2-1 = Real.cosh (8*Klein.Hexagonal.scale) := by
      rw [show 8*Klein.Hexagonal.scale = 2*(4*Klein.Hexagonal.scale) by ring,Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (4*Klein.Hexagonal.scale)]
    rw [two,←Klein.Hexagonal.cosh_dist,Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,
      abs_of_pos (mul_pos (by norm_num) Klein.Hexagonal.scale_pos)] at h
    exact h

theorem quartic_discrete : quartic.Discrete := by
  intro K J hK hJ
  have s := Klein.Hexagonal.scale_pos
  obtain ⟨a,-,fa,ca⟩ := (hK.image ofSky_cont).finite_cover_balls s
  obtain ⟨b,-,fb,cb⟩ := (hJ.image ofSky_cont).finite_cover_balls s
  have pick (γ : quartic.Δ) (h : ((γ • ·) '' K) ∩ J ≠ ∅) : ∃ x ∈ a, ∃ y ∈ b, ∃ q, dist q x < Klein.Hexagonal.scale ∧
      dist (move γ q) y < Klein.Hexagonal.scale := by
    obtain ⟨_,⟨k,hk,rfl⟩,hj⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨x,hx,mx⟩ := mem_iUnion₂.mp (ca (mem_image_of_mem _ hk))
    obtain ⟨y,hy,my⟩ := mem_iUnion₂.mp (cb (mem_image_of_mem _ hj))
    exact ⟨x,hx,y,hy,ofSky k,mx,my⟩
  choose! x hx y hy q h1 h2 using pick
  refine Finite.of_finite_image (f := fun γ => (x γ,y γ)) ((fa.prod fb).subset ?_) ?_
  · rintro _ ⟨γ,h,rfl⟩; exact ⟨hx γ h,hy γ h⟩
  · intro γ h δ k e
    by_contra n
    have ex : x γ = x δ := congrArg Prod.fst e
    have ey : y γ = y δ := congrArg Prod.snd e
    have f := move_far n (q γ)
    have a1 := h1 γ h; have a2 := h2 γ h; have b1 := h1 δ k; have b2 := h2 δ k
    rw [ex] at a1; rw [ey] at a2
    have c1 := dist_triangle_right (q γ) (q δ) (x δ)
    have c2 := dist_triangle_right (move γ (q γ)) (move δ (q δ)) (y δ)
    have c3 := dist_triangle (move γ (q γ)) (move δ (q δ)) (move δ (q γ))
    rw [(move δ).dist_eq,dist_comm (q δ)] at c3
    linarith

theorem quartic_closed : Closed quartic := by
  refine ⟨quartic_discrete,?_⟩
  have one := Klein.Hexagonal.quartic_single
  haveI : LocallyCompactSpace UnitVector := flatten.isClosedEmbedding.locallyCompactSpace
  choose N cN hN using fun q : UnitVector => exists_compact_mem_nhds q
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun q : UnitVector => fit.down '' interior (N q))
    (fun q => fit.down_open one _ isOpen_interior) (fun z _ => by
      obtain ⟨q,rfl⟩ := fit.down_onto one z
      exact mem_iUnion.mpr ⟨q,q,mem_interior_iff_mem_nhds.mpr (hN q),rfl⟩)
  let up : UnitVector → Sky := fun q => ⟨coord3 q,coord3_upper q⟩
  have uc : Continuous up := by
    have u := Klein.Hexagonal.under_cont
    have m : Continuous fun q : UnitVector => q.time := by
      have := Klein.Hexagonal.continuous_plane_pair Klein.Hexagonal.UnitVector.base
      simpa [UnitVector.pair,UnitVector.base] using this
    exact (m.prodMk u).subtype_mk _
  refine ⟨up '' ⋃ q ∈ t, N q,(t.isCompact_biUnion fun q _ => cN q).image uc,fun p => ?_⟩
  obtain ⟨q,hq,r,hr,e⟩ := mem_iUnion₂.mp (ht (mem_univ (fit.down (ofSky p))))
  obtain ⟨γ,h⟩ := proj_eq.mp ((fit.down_iff one).mp e.symm)
  exact ⟨γ,r,mem_iUnion₂.mpr ⟨q,hq,interior_subset hr⟩,Subtype.ext h.symm⟩

/-! ### Translations -/

theorem ad_diagonal {l : ℝ} (big : 1 < |l|) (p : Space) : ad !![l,0;0,l⁻¹] p = boost (2*Real.log |l|) p := by
  have pos := one_pos.trans big
  have e : Real.exp (2*Real.log |l|) = l^2 := by rw [two_mul,Real.exp_add,Real.exp_log pos,←sq,sq_abs]
  have f : Real.exp (-(2*Real.log |l|)) = (l⁻¹)^2 := by rw [Real.exp_neg,e,inv_pow]
  have n : l ≠ 0 := by rintro rfl; norm_num at big
  have i : l*l⁻¹ = 1 := mul_inv_cancel₀ n
  obtain ⟨t,x,y⟩ := p
  generalize 2*Real.log |l| = d at *
  ext <;> simp [ad,vec,pure3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,boost,Real.cosh_eq,Real.sinh_eq,e,f]
  · ring
  · ring
  · linear_combination y*i

theorem hyperbolic {m : SplitMatrix} (h : m.det = 1) (big : 2 < |m.trace|) :
    ∃ (D : Lin) (l : ℝ), Lorentz D ∧ 0 < l ∧ ∀ p, D (ad m p) = boost l (D p) := by
  rw [Matrix.det_fin_two] at h
  rw [Matrix.trace_fin_two] at big
  obtain ⟨x⟩ := Klein.Holonomy.axis h big
  let k := √(x.p*x.s-x.q*x.r)
  have kk : k^2 = x.p*x.s-x.q*x.r := Real.sq_sqrt x.pos.le
  have kp : k ≠ 0 := (Real.sqrt_pos.mpr x.pos).ne'
  let P : SplitMatrix := k⁻¹ • !![x.p,x.q;x.r,x.s]
  have dP : P.det = 1 := by
    simp only [P,Matrix.det_fin_two,Matrix.smul_apply,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const,smul_eq_mul]
    field_simp; linarith
  have c : P*m = !![x.l,0;0,x.l⁻¹]*P := by
    obtain ⟨u1,u2⟩ := x.up; obtain ⟨d1,d2⟩ := x.down
    ext i j; fin_cases i <;> fin_cases j <;> simp [P,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination k⁻¹*u1
    · linear_combination k⁻¹*u2
    · linear_combination k⁻¹*d1
    · linear_combination k⁻¹*d2
  refine ⟨adLin P dP,2*Real.log |x.l|,adLin_lorentz P dP,mul_pos two_pos (Real.log_pos x.big),fun p => ?_⟩
  rw [adLin_apply,adLin_apply,←ad_mul,c,ad_mul,ad_diagonal x.big]

/-- A list of the lengths of all translations in the group. -/
theorem quartic_loops : ∃ l, Loops quartic l := by
  classical
  haveI := quartic_discrete.plane
  haveI : Countable quartic.Δ := group_countable quartic.Δ V
  have hyp (γ : quartic.Δ) : ∃ (D : Lin) (l : ℝ), Lorentz D ∧ 0 < l ∧ (γ ≠ 1 → ∀ p, D (γ.val p) = boost l (D p)) := by
    by_cases n : γ = 1
    · exact ⟨ContinuousLinearEquiv.refl ℝ Space,1,⟨fun _ => .rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩,one_pos,fun h => (h n).elim⟩
    · obtain ⟨L,m,hm,e⟩ := γ
      have big : 2 < |m.trace| := by
        rcases trace_gap hm with t|t
        · exact (n (Subtype.ext (ContinuousLinearEquiv.ext (funext fun p => (e p).trans (t p))))).elim
        · have : 1 < Real.cosh (4*Klein.Hexagonal.scale) := Real.one_lt_cosh.mpr (mul_pos four_pos Klein.Hexagonal.scale_pos).ne'
          refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
          rw [sq_abs]; nlinarith
      obtain ⟨D,l,hD,hl,k⟩ := hyperbolic hm.1 big
      exact ⟨D,l,hD,hl,fun _ p => by change D (L p) = _; rw [e]; exact k p⟩
  choose D l hD hl k using hyp
  obtain ⟨f,hf⟩ := exists_surjective_nat quartic.Δ
  exact ⟨l ∘ f,fun i => hl _,fun γ n => by
    obtain ⟨i,rfl⟩ := hf γ
    exact ⟨D _,i,1,hD _,le_rfl,fun p => by rw [k _ n,Nat.cast_one,one_mul]; rfl⟩⟩

def lengths : ℕ → ℝ := quartic_loops.choose
theorem translations : Loops quartic lengths := quartic_loops.choose_spec

/-- The first eigenvalue of the glued model is that of the plane modulo the group of the quartic. -/
theorem glued_first : Klein.Hexagonal.first (Klein.Hexagonal.Glued Klein.Hexagonal.reference) = quartic_closed.first translations :=
  glued_quartic.first_eq quartic_closed translations

#print axioms quartic_closed
#print axioms translations
#print axioms glued_first
end
end Klein.Order
