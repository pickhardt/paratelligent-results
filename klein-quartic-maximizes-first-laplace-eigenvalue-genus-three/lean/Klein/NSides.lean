import NCollar

/-! # The two sides of a cuff carry the two bank labels -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Filter Topology Pf Pf.Homology Short
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

theorem sky_pair (x y : Sky) : 1 ≤ lo x.val y.val := by
  have hx := unit_sky x
  have hy := unit_sky y
  have px := up_sky x
  have py := up_sky y
  obtain ⟨⟨x₀,x₁,x₂⟩,_⟩ := x
  obtain ⟨⟨y₀,y₁,y₂⟩,_⟩ := y
  simp only [lo] at *
  have h : 1+(x₁*y₁+x₂*y₂) ≤ x₀*y₀ := by
    apply le_of_sq_le_sq _ (mul_pos px py).le
    have e : (x₀*y₀)^2 = (1+(x₁*x₁+x₂*x₂))*(1+(y₁*y₁+y₂*y₂)) := by
      rw [show 1+(x₁*x₁+x₂*x₂) = x₀*x₀ by linarith only [hx],
        show 1+(y₁*y₁+y₂*y₂) = y₀*y₀ by linarith only [hy]]; ring
    rw [e]
    nlinarith only [sq_nonneg (x₁-y₁),sq_nonneg (x₂-y₂),sq_nonneg (x₁*y₂-x₂*y₁)]
  linarith only [h]

def chordAt (x y : Sky) (t : ℝ) : Sp := (1-t) • x.val + t • y.val

theorem chordAt_norm (x y : Sky) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ lo (chordAt x y t) (chordAt x y t) := by
  have p := sky_pair x y
  have e : lo (chordAt x y t) (chordAt x y t) = 1+2*(t*(1-t))*(lo x.val y.val-1) := by
    simp only [chordAt,lo_add,lo_smul,lo_add',lo_smul',unit_sky,lo_comm y.val x.val]; ring
  rw [e]
  have := mul_nonneg (mul_nonneg two_pos.le (mul_nonneg h.1 (sub_nonneg.mpr h.2))) (sub_nonneg.mpr p)
  linarith only [this]

/-- A collar on one side of a line is connected. -/
theorem half_connected (N : Sp) (e : ℝ) {w : ℝ} :
    IsPreconnected {v : Sky | 0 < e*lo N v.val ∧ |lo N v.val| ≤ w} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  let r : ℝ → ℝ := fun t => (√(lo (chordAt x y t) (chordAt x y t)))⁻¹
  have pos {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < r t ∧ r t ≤ 1 ∧
      r t*r t*lo (chordAt x y t) (chordAt x y t) = 1 := by
    have n := chordAt_norm x y h
    have s : 1 ≤ √(lo (chordAt x y t) (chordAt x y t)) := Real.one_le_sqrt.mpr n
    have s₀ := one_pos.trans_le s
    refine ⟨inv_pos.mpr s₀,inv_le_one_of_one_le₀ s,?_⟩
    have q := Real.mul_self_sqrt (one_pos.trans_le n).le
    change (√_)⁻¹*(√_)⁻¹*_ = 1
    nth_rewrite 3 [←q]
    field_simp
  let γ : Set.Icc (0:ℝ) 1 → Sky := fun t => ⟨r t • chordAt x y t, by
    obtain ⟨p,_,u⟩ := pos t.2
    constructor
    · change lo (r t • chordAt x y t) (r t • chordAt x y t) = 1
      rw [lo_smul,lo_smul',←mul_assoc,u]
    · change 0 < r t*((1-t)*x.val.1+t*y.val.1)
      refine mul_pos p ?_
      have a := up_sky x
      have b := up_sky y
      rcases eq_or_lt_of_le t.2.1 with h|h
      · rw [←h]; linarith only [a]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) a.le) (mul_pos h b)⟩
  have cb : Continuous fun t : Set.Icc (0:ℝ) 1 => chordAt x y t := by unfold chordAt; fun_prop
  have cl : Continuous fun t : Set.Icc (0:ℝ) 1 => lo (chordAt x y t) (chordAt x y t) := by
    unfold lo; fun_prop
  have cγ : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.smul ?_ cb) _
    exact (Real.continuous_sqrt.comp cl).inv₀ fun t =>
      (Real.sqrt_pos.mpr (one_pos.trans_le (chordAt_norm x y t.2))).ne'
  haveI : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have val (t : Set.Icc (0:ℝ) 1) : lo N (γ t).val = r t*((1-t)*lo N x.val+t*lo N y.val) := by
    change lo N (r t • chordAt x y t) = _
    simp only [chordAt,lo_add',lo_smul']
  refine ⟨Set.range γ,?_,?_,?_,isPreconnected_range cγ⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨p,p₁,_⟩ := pos t.2
    have t₁ := sub_nonneg.mpr t.2.2
    constructor
    · rw [val]
      have : 0 < (1-t)*(e*lo N x.val)+t*(e*lo N y.val) := by
        rcases eq_or_lt_of_le t.2.1 with h|h
        · rw [←h]; linarith only [hx.1]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg t₁ hx.1.le) (mul_pos h hy.1)
      have := mul_pos p this
      linarith only [this]
    · rw [val,abs_mul,abs_of_pos p]
      have b : |(1-t)*lo N x.val+t*lo N y.val| ≤ w := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg t₁,abs_of_nonneg t.2.1]
        have h₁ := mul_le_mul_of_nonneg_left hx.2 t₁
        have h₂ := mul_le_mul_of_nonneg_left hy.2 t.2.1
        linarith only [h₁,h₂]
      exact (mul_le_of_le_one_left (abs_nonneg _) p₁).trans b
  · refine ⟨⟨0,by simp⟩,Subtype.ext ?_⟩
    change r 0 • chordAt x y 0 = _
    have : chordAt x y 0 = x.val := by simp [chordAt]
    simp only [r,this,unit_sky,Real.sqrt_one,inv_one,one_smul]
  · refine ⟨⟨1,by simp⟩,Subtype.ext ?_⟩
    change r 1 • chordAt x y 1 = _
    have : chordAt x y 1 = y.val := by simp [chordAt]
    simp only [r,this,unit_sky,Real.sqrt_one,inv_one,one_smul]

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {J : Frames a} {c : Mark.L} (T : TopologyOn a) {q : Complement C.v id c} (P : Patches T.plane q)

theorem side_constant (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l i < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path i r = C.path j s → i = j)
    {i : ℕ} (hi : i ∈ c) {g : D.Γ} (A : Axis J g i) {e : ℝ} {u v : Sky}
    (hu : 0 < e*lo A.N u.val ∧ |lo A.N u.val| ≤ 0.6)
    (hv : 0 < e*lo A.N v.val ∧ |lo A.N v.val| ≤ 0.6) :
    pieceOf T P (down a u) = pieceOf T P (down a v) := by
  letI := quotient a
  letI : TopologicalSpace ℕ := ⊥
  letI : DiscreteTopology ℕ := discreteTopology_bot _
  have cd : Continuous (down a) := continuous_coinduced_rng
  have k : ContinuousOn (pieceOf T P ∘ down a) {v : Sky | 0 < e*lo A.N v.val ∧ |lo A.N v.val| ≤ 0.6} :=
    (piece_continuous T P).comp cd.continuousOn fun v hv =>
      collar_away sys short apart hi A (fun z => by
        have h : 0 < e*lo A.N v.val := hv.1
        rw [z,mul_zero] at h; exact lt_irrefl _ h) hv.2
  exact (half_connected A.N e).constant k hu hv

/-- Each bank label occurs next to the cuff. -/
theorem bank_seen (H : Potentials P) (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l i < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path i r = C.path j s → i = j)
    {i : ℕ} (hi : i ∈ c) (b : Bool)
    (other : ∃ j ∈ c, j ≠ i ∧ ∃ d, banks q j d = banks q i b) {g : D.Γ} (A : Axis J g i) :
    ∃ v : Sky, lo A.N v.val ≠ 0 ∧ |lo A.N v.val| ≤ 0.6 ∧
      pieceOf T P (down a v) = banks q i b := by
  by_contra none
  push_neg at none
  set n := banks q i b
  have hn : n < q.cells.length := bank_valid q hi b
  have up {p : Space} (hp : p ∈ closure (P.zone n)) : upper p := P.sheet n hn hp
  let z : Sky := ⟨H.lift i b,up (H.bank i hi b)⟩
  obtain ⟨f,hf⟩ := orbit J (u := z) (v := move J g (line a i 0)) (by
    rw [down_move,down_line]; exact H.point i hi b)
  let h : Space → ℝ := fun p => lo A.N ((J.T f).L p)
  have ch : Continuous h := by
    have := (J.T f).L.continuous
    unfold h lo; fun_prop
  have hz : h (H.lift i b) = 0 := by
    change lo A.N (move J f z).val = 0
    rw [hf]; exact A.on 0
  have small {p : Space} (hp : p ∈ P.zone n) (k : |h p| ≤ 0.6) : h p = 0 := by
    by_contra ne
    let v : Sky := ⟨p,up (subset_closure hp)⟩
    refine none (move J f v) ne k ?_
    refine pieceOf_eq T P (collar_away sys short apart hi A ne k) hn ?_
    rw [down_move]
    exact ⟨p,subset_closure hp,rfl⟩
  obtain ⟨p₀,h₀,k₀⟩ : ∃ p ∈ P.zone n, |h p| < 0.6 := by
    have o : IsOpen {p | |h p| < 0.6} := isOpen_lt ch.abs continuous_const
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp (H.bank i hi b) _ o (by
      change |h _| < 0.6; rw [hz,abs_zero]; norm_num)
    exact ⟨p,hq,hp⟩
  have flat : ∀ p ∈ P.zone n, h p = 0 := by
    intro p hp
    by_contra ne
    have big : 0.6 < |h p| := by
      by_contra k; exact ne (small hp (not_lt.mp k))
    have im := (P.connected n hn).isPreconnected.intermediate_value h₀ hp ch.abs.continuousOn
    obtain ⟨y,hy,e⟩ := im (show (0.3:ℝ) ∈ Set.Icc |h p₀| |h p| by
      rw [small h₀ k₀.le,abs_zero]; exact ⟨by norm_num,by linarith only [big]⟩)
    have e' : |h y| = 0.3 := e
    rw [small hy (by rw [e']; norm_num),abs_zero] at e'
    norm_num at e'
  have flat' : ∀ p ∈ closure (P.zone n), h p = 0 := fun p hp =>
    closure_minimal flat (isClosed_eq ch continuous_const) hp
  obtain ⟨j,hj,ne,d,hd⟩ := other
  have mem : H.lift j d ∈ closure (P.zone n) := by rw [←hd]; exact H.bank j hj d
  let y : Sky := ⟨H.lift j d,up mem⟩
  obtain ⟨s,hs⟩ := (A.wall (move J f y)).mp (flat' _ mem)
  have := congrArg (down a) hs
  rw [down_move,down_move,down_line] at this
  exact ne (apart i hi j hj _ _ (this.symm.trans (H.point j hj d))).symm

/-- One side of a cuff has the label of one bank, the other side that of the other bank. -/
theorem sides (H : Potentials P) (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l i < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path i r = C.path j s → i = j)
    {i : ℕ} (hi : i ∈ c) (two : banks q i true ≠ banks q i false)
    (other : ∀ b, ∃ j ∈ c, j ≠ i ∧ ∃ d, banks q j d = banks q i b) {g : D.Γ} (A : Axis J g i) :
    ∃ e : ℝ, e*e = 1 ∧ ∀ v : Sky, |lo A.N v.val| ≤ 0.6 →
      (0 < e*lo A.N v.val → pieceOf T P (down a v) = banks q i true) ∧
      (e*lo A.N v.val < 0 → pieceOf T P (down a v) = banks q i false) := by
  obtain ⟨u,u₀,u₁,hu⟩ := bank_seen T P H sys short apart hi true (other true) A
  obtain ⟨w,w₀,w₁,hw⟩ := bank_seen T P H sys short apart hi false (other false) A
  obtain ⟨e,ee,eu⟩ : ∃ e : ℝ, e*e = 1 ∧ 0 < e*lo A.N u.val := by
    rcases lt_or_gt_of_ne u₀ with h|h
    · exact ⟨-1,by norm_num,by linarith only [h]⟩
    · exact ⟨1,by norm_num,by linarith only [h]⟩
  have e₀ : e ≠ 0 := by rintro rfl; norm_num at ee
  have ew : e*lo A.N w.val < 0 := by
    by_contra k
    have k' := lt_of_le_of_ne (not_lt.mp k) (mul_ne_zero e₀ w₀).symm
    exact two (hu.symm.trans ((side_constant T P sys short apart hi A ⟨eu,u₁⟩ ⟨k',w₁⟩).trans hw))
  refine ⟨e,ee,fun v hv => ⟨fun p => ?_,fun p => ?_⟩⟩
  · exact (side_constant T P sys short apart hi A ⟨p,hv⟩ ⟨eu,u₁⟩).trans hu
  · exact (side_constant T P sys short apart hi A (e := -e) ⟨by linarith only [p],hv⟩
      ⟨by linarith only [ew],w₁⟩).trans hw

#print axioms sides
end
end Klein.Pants.Weave.Paving.Joint
