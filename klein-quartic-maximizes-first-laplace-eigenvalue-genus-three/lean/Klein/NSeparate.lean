import NOrient
import NPants

/-! # The label changes across a cuff of a hexagon
A hexagon is connected and free of cuffs, so it has one label. It touches
the lines of two consecutive cuffs, and these have one common vertex. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Short Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 38000

theorem time_pos {u : Sp} (y : Sky) (uu : 0 < lo u u) (h : 0 < lo y.val u) : 0 < u.1 := by
  by_contra k
  rcases lt_or_eq_of_le (not_lt.mp k) with n|n
  · let r := √(lo u u)
    have r₀ : 0 < r := Real.sqrt_pos.mpr uu
    have rr : r*r = lo u u := Real.mul_self_sqrt uu.le
    let z : Sky := ⟨(-r⁻¹) • u,by
      constructor
      · change lo _ _ = 1
        rw [lo_smul,lo_smul',←rr]; field_simp
      · change 0 < -r⁻¹*u.1
        exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr r₀)) n⟩
    have p := sky_pair y z
    change 1 ≤ lo y.val ((-r⁻¹) • u) at p
    rw [lo_smul'] at p
    have := mul_pos (inv_pos.mpr r₀) h
    linarith only [p,this]
  · simp only [lo,n] at uu
    nlinarith only [uu,mul_self_nonneg u.2.1,mul_self_nonneg u.2.2]

/-- A set closed under normalized segments is connected. -/
theorem cone_connected {S : Set Sky} (closed : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∀ r : ℝ, 0 < r → ∀ v : Sky, v.val = r • chordAt x y t → v ∈ S) : IsPreconnected S := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  let r : ℝ → ℝ := fun t => (√(lo (chordAt x y t) (chordAt x y t)))⁻¹
  have pos {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < r t ∧
      r t*r t*lo (chordAt x y t) (chordAt x y t) = 1 := by
    have n := one_pos.trans_le (chordAt_norm x y h)
    have s₀ := Real.sqrt_pos.mpr n
    refine ⟨inv_pos.mpr s₀,?_⟩
    have q := Real.mul_self_sqrt n.le
    change (√_)⁻¹*(√_)⁻¹*_ = 1
    nth_rewrite 3 [←q]
    field_simp
  let γ : Set.Icc (0:ℝ) 1 → Sky := fun t => ⟨r t • chordAt x y t, by
    obtain ⟨p,u⟩ := pos t.2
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
  have cγ : Continuous γ := Continuous.subtype_mk
    (((Real.continuous_sqrt.comp cl).inv₀ fun t =>
      (Real.sqrt_pos.mpr (one_pos.trans_le (chordAt_norm x y t.2))).ne').smul cb) _
  haveI : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  refine ⟨Set.range γ,?_,?_,?_,isPreconnected_range cγ⟩
  · rintro _ ⟨t,rfl⟩
    exact closed x hx y hy t t.2 _ (pos t.2).1 _ rfl
  · refine ⟨⟨0,by simp⟩,Subtype.ext ?_⟩
    change r 0 • chordAt x y 0 = _
    have : chordAt x y 0 = x.val := by simp [chordAt]
    simp only [r,this,unit_sky,Real.sqrt_one,inv_one,one_smul]
  · refine ⟨⟨1,by simp⟩,Subtype.ext ?_⟩
    change r 1 • chordAt x y 1 = _
    have : chordAt x y 1 = y.val := by simp [chordAt]
    simp only [r,this,unit_sky,Real.sqrt_one,inv_one,one_smul]

theorem tile_connected (T : Hex.Tile) : IsPreconnected {v : Sky | T.In v.val} := by
  refine cone_connected fun x hx y hy t ht r hr v hv => ?_
  have t₁ := sub_nonneg.mpr ht.2
  have e (n : Sp) : lo n v.val = r*((1-t)*lo n x.val+t*lo n y.val) := by
    rw [hv]; simp only [chordAt,lo_add',lo_smul']
  constructor
  · intro i
    rw [e]
    refine mul_pos hr ?_
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [←h]; have := hx.1 i; linarith only [this]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg t₁ (hx.1 i).le) (mul_pos h (hy.1 i))
  · intro i
    rw [e]
    exact mul_nonneg hr.le (add_nonneg (mul_nonneg t₁ (hx.2 i)) (mul_nonneg ht.1 (hy.2 i)))

/-- A positive combination of the seams, normalized, is a point of the tile. -/
theorem tile_point {T : Hex.Tile} (ok : T.Ok) (y : Sky) (hy : ∀ i, 0 < lo (T.seam i) y.val)
    {x₀ x₁ x₂ : ℝ} (p₀ : 0 < x₀) (p₁ : 0 < x₁) (p₂ : 0 < x₂)
    (h₁ : x₁ ≤ 1) (h₂ : x₂ ≤ 1)
    (big : (x₀ = 1 ∧ x₁ = 1) ∨ (x₀ = 1 ∧ x₂ = 1)) :
    ∃ v : Sky, T.In v.val ∧ lo (T.cuff 0) v.val ≤ x₂*lo (T.cuff 0) (T.seam 2) ∧
      lo (T.cuff 1) v.val ≤ x₁*lo (T.cuff 1) (T.seam 1) := by
  let u : Sp := x₀ • T.seam 0+x₁ • T.seam 1+x₂ • T.seam 2
  have w₀ := ok.wide 0 1 (by decide)
  have w₁ := ok.wide 0 2 (by decide)
  have w₂ := ok.wide 1 2 (by decide)
  have e (n : Sp) : lo n u = x₀*lo n (T.seam 0)+x₁*lo n (T.seam 1)+x₂*lo n (T.seam 2) := by
    simp only [u,lo_add',lo_smul']
  have z {n : Fin 3} {i : Fin 3} (h : n.val+i.val ≠ 2) := ok.square n i h
  have c₀ : lo (T.cuff 0) u = x₂*lo (T.cuff 0) (T.seam 2) := by
    rw [e,z (by decide),z (by decide)]; ring
  have c₁ : lo (T.cuff 1) u = x₁*lo (T.cuff 1) (T.seam 1) := by
    rw [e,z (n := 1) (i := 0) (by decide),z (n := 1) (i := 2) (by decide)]; ring
  have c₂ : lo (T.cuff 2) u = x₀*lo (T.cuff 2) (T.seam 0) := by
    rw [e,z (n := 2) (i := 1) (by decide),z (n := 2) (i := 2) (by decide)]; ring
  have s₀ : lo (T.seam 0) u = -x₀+x₁*lo (T.seam 0) (T.seam 1)+x₂*lo (T.seam 0) (T.seam 2) := by
    rw [e,ok.seam]; ring
  have s₁ : lo (T.seam 1) u = x₀*lo (T.seam 0) (T.seam 1)-x₁+x₂*lo (T.seam 1) (T.seam 2) := by
    rw [e,ok.seam,lo_comm (T.seam 1) (T.seam 0)]; ring
  have s₂ : lo (T.seam 2) u = x₀*lo (T.seam 0) (T.seam 2)+x₁*lo (T.seam 1) (T.seam 2)-x₂ := by
    rw [e,ok.seam,lo_comm (T.seam 2) (T.seam 0),lo_comm (T.seam 2) (T.seam 1)]; ring
  have m₀ := mul_le_mul_of_nonneg_left w₀ p₁.le
  have m₁ := mul_le_mul_of_nonneg_left w₁ p₂.le
  have m₂ := mul_le_mul_of_nonneg_left w₀ p₀.le
  have m₃ := mul_le_mul_of_nonneg_left w₂ p₂.le
  have m₄ := mul_le_mul_of_nonneg_left w₁ p₀.le
  have m₅ := mul_le_mul_of_nonneg_left w₂ p₁.le
  have g₀ : 0 ≤ lo (T.seam 0) u := by
    rw [s₀]; rcases big with ⟨a,b⟩|⟨a,b⟩ <;> nlinarith only [m₀,m₁,p₁,p₂,a,b]
  have g₁ : 0 ≤ lo (T.seam 1) u := by
    rw [s₁]; rcases big with ⟨a,b⟩|⟨a,b⟩ <;> nlinarith only [m₂,m₃,h₁,p₂,a,b]
  have g₂ : 0 ≤ lo (T.seam 2) u := by
    rw [s₂]; rcases big with ⟨a,b⟩|⟨a,b⟩ <;> nlinarith only [m₄,m₅,h₂,p₁,a,b]
  have uu : 1 ≤ lo u u := by
    have : lo u u = x₀*lo (T.seam 0) u+x₁*lo (T.seam 1) u+x₂*lo (T.seam 2) u := by
      conv_lhs => rw [show lo u u = lo (x₀ • T.seam 0+x₁ • T.seam 1+x₂ • T.seam 2) u from rfl]
      simp only [lo_add,lo_smul]
    rw [this]
    rcases big with ⟨a,b⟩|⟨a,b⟩
    · have k₀ : 2.62 ≤ lo (T.seam 0) u := by rw [s₀]; nlinarith only [m₀,m₁,p₂,a,b]
      have k₁ := mul_nonneg p₁.le g₁
      have k₂ := mul_nonneg p₂.le g₂
      rw [a]; linarith only [k₀,k₁,k₂]
    · have k₀ : 2.62 ≤ lo (T.seam 0) u := by rw [s₀]; nlinarith only [m₀,m₁,p₁,a,b]
      have k₁ := mul_nonneg p₁.le g₁
      have k₂ := mul_nonneg p₂.le g₂
      rw [a]; linarith only [k₀,k₁,k₂]
  have up : 0 < u.1 := time_pos y (one_pos.trans_le uu) (by
    rw [e,lo_comm _ (T.seam 0),lo_comm _ (T.seam 1),lo_comm _ (T.seam 2)]
    exact add_pos (add_pos (mul_pos p₀ (hy 0)) (mul_pos p₁ (hy 1))) (mul_pos p₂ (hy 2)))
  let r := √(lo u u)
  have r₁ : 1 ≤ r := Real.one_le_sqrt.mpr uu
  have r₀ := one_pos.trans_le r₁
  have rr : r*r = lo u u := Real.mul_self_sqrt (one_pos.trans_le uu).le
  have i₀ := inv_pos.mpr r₀
  have i₁ := inv_le_one_of_one_le₀ r₁
  have hi (i : Fin 3) (j : Fin 3) (h : i.val+j.val = 2) : 0 < lo (T.cuff i) (T.seam j) :=
    lt_of_lt_of_le (by norm_num) (ok.high i j h)
  refine ⟨⟨r⁻¹ • u,?_,mul_pos i₀ up⟩,⟨?_,?_⟩,?_,?_⟩
  · change lo (r⁻¹ • u) (r⁻¹ • u) = 1
    rw [lo_smul,lo_smul',←rr]; field_simp
  · intro i
    change 0 < lo _ (r⁻¹ • u)
    rw [lo_smul']
    refine mul_pos i₀ ?_
    fin_cases i
    · exact c₀ ▸ mul_pos p₂ (hi 0 2 rfl)
    · exact c₁ ▸ mul_pos p₁ (hi 1 1 rfl)
    · exact c₂ ▸ mul_pos p₀ (hi 2 0 rfl)
  · intro i
    change 0 ≤ lo _ (r⁻¹ • u)
    rw [lo_smul']
    refine mul_nonneg i₀.le ?_
    fin_cases i
    · exact g₀
    · exact g₁
    · exact g₂
  · change lo _ (r⁻¹ • u) ≤ _
    rw [lo_smul',c₀]
    exact mul_le_of_le_one_left (mul_pos p₂ (hi 0 2 rfl)).le i₁
  · change lo _ (r⁻¹ • u) ≤ _
    rw [lo_smul',c₁]
    exact mul_le_of_le_one_left (mul_pos p₁ (hi 1 1 rfl)).le i₁

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

theorem meet_once (n : Primitive.Named g c q) : ∀ p ∈ c, ∀ k ∈ c, p ≠ k → ∀ v w : Fin 4,
    p ∈ vertexCuffs c v → k ∈ vertexCuffs c v → p ∈ vertexCuffs c w → k ∈ vertexCuffs c w → v = w := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

namespace Labels
variable (L : Labels J c rank label)
include L

/-- The two labels next to any lift of a cuff. -/
theorem around {p : ℕ} (hp : p ∈ c) (g : D.Γ) {N : Sp} (nn : lo N N = -1)
    (on : ∀ s, lo N (move J g (line a (rank p) s)).val = 0) :
    ∃ x y : Fin 4, x ≠ y ∧ p ∈ vertexCuffs c x ∧ p ∈ vertexCuffs c y ∧
      ∀ v : Sky, |lo N v.val| ≤ 0.6 → (0 < lo N v.val → label (down a v) = x) ∧
        (lo N v.val < 0 → label (down a v) = y) := by
  obtain ⟨B⟩ := axis J g (rank p)
  let N' := (J.T g).L (L.A p).N
  have back (v : Sky) : lo N' v.val = lo (L.A p).N (move J g⁻¹ v).val := by
    have h := (J.T g).inner (L.A p).N (move J g⁻¹ v).val
    have e : (J.T g).L (move J g⁻¹ v).val = v.val := by
      change (move J g (move J g⁻¹ v)).val = _
      rw [←move_mul,mul_inv_cancel]; exact J.one _
    rw [e] at h; exact h
  have nn' : lo N' N' = -1 := ((J.T g).inner _ _).trans (L.A p).unit
  have on' (s : ℝ) : lo N' (move J g (line a (rank p) s)).val = 0 := by
    rw [back,←move_mul,inv_mul_cancel]
    exact (L.A p).on s
  obtain ⟨e,ee,he⟩ := B.same nn on
  obtain ⟨f,ff,hf⟩ := B.same nn' on'
  have rel : N = (e*f) • N' := by
    rw [he,hf,smul_smul,show e*f*f = e by linear_combination e*ff]
  have near (v : Sky) := L.near p hp (move J g⁻¹ v)
  simp only [down_move,←back] at near
  obtain ⟨h₁,h₂⟩ := L.ends p hp
  have sq : (e*f)*(e*f) = 1 := by linear_combination f*f*ee+ff
  rcases mul_self_eq_one_iff.mp sq with h|h
  · rw [h,one_smul] at rel
    exact ⟨_,_,L.diff p hp,h₁,h₂,by rw [rel]; exact near⟩
  · rw [h,neg_one_smul] at rel
    refine ⟨_,_,(L.diff p hp).symm,h₂,h₁,fun v hv => ?_⟩
    have ev : lo N v.val = -lo N' v.val := by rw [rel,lo_neg]
    rw [ev,abs_neg] at hv
    rw [ev]
    exact ⟨fun k => (near v hv).2 (by linarith only [k]),fun k => (near v hv).1 (by linarith only [k])⟩

/-- Beyond a cuff of the hexagon the label is no longer that of the hexagon. -/
theorem beyond (n : Primitive.Named g c q) {p k : ℕ} {P K : D.Γ} (hp : p ∈ c) (hk : k ∈ c)
    (pk : p ≠ k) {pant : Fin 4} (vp : p ∈ vertexCuffs c pant) (vk : k ∈ vertexCuffs c pant)
    (T : Hex.Tile) (ok : T.Ok) (clear : ∀ v : Sky, T.In v.val → down a v ∈ away C rank c)
    (onP : ∀ t, lo (T.cuff 0) (move J P (line a (rank p) t)).val = 0)
    (onK : ∀ t, lo (T.cuff 1) (move J K (line a (rank k) t)).val = 0)
    (seen : ∃ y : Sky, ∀ i, 0 < lo (T.seam i) y.val) (s : ℝ) :
    ∀ᶠ v : Sky in 𝓝 (move J P (line a (rank p) s)),
      lo (T.cuff 0) v.val < 0 → label (down a v) ≠ pant := by
  obtain ⟨y,hy⟩ := seen
  obtain ⟨x₁,x₂,d,e₁,_,nP⟩ := L.around hp P (ok.cuff 0) onP
  obtain ⟨z₁,_,_,f₁,_,nK⟩ := L.around hk K (ok.cuff 1) onK
  have const {u v : Sky} (hu : T.In u.val) (hv : T.In v.val) :
      label (down a u) = label (down a v) := by
    letI := quotient a
    letI : TopologicalSpace (Fin 4) := ⊥
    letI : DiscreteTopology (Fin 4) := discreteTopology_bot _
    have cd : Continuous (down a) := continuous_coinduced_rng
    exact (tile_connected T).constant (f := label ∘ down a)
      (L.continuous.comp cd.continuousOn fun v hv => clear v hv) hu hv
  have small {h : ℝ} (h₀ : 2.7 ≤ h) : 0 < min 1 (0.6/h) ∧ min 1 (0.6/h)*h ≤ 0.6 := by
    have h' : 0 < h := lt_of_lt_of_le (by norm_num) h₀
    refine ⟨lt_min one_pos (div_pos (by norm_num) h'),?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h'.le).trans (div_mul_cancel₀ _ h'.ne').le
  obtain ⟨t₀,t₁⟩ := small (ok.high 0 2 rfl)
  obtain ⟨r₀,r₁⟩ := small (ok.high 1 1 rfl)
  obtain ⟨u,hu,b,_⟩ := tile_point ok y hy one_pos one_pos t₀ le_rfl (min_le_left _ _)
    (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨w,hw,_,b'⟩ := tile_point ok y hy one_pos r₀ one_pos (min_le_left _ _) le_rfl
    (Or.inr ⟨rfl,rfl⟩)
  have lu : label (down a u) = x₁ :=
    (nP u (by rw [abs_of_pos (hu.1 0)]; exact b.trans t₁)).1 (hu.1 0)
  have lw : label (down a w) = z₁ :=
    (nK w (by rw [abs_of_pos (hw.1 1)]; exact b'.trans r₁)).1 (hw.1 1)
  have xz : x₁ = z₁ := lu.symm.trans ((const hu hw).trans lw)
  have xp : x₁ = pant := meet_once n p hp k hk pk _ _ e₁ (xz ▸ f₁) vp vk
  have cn : Continuous fun v : Sky => |lo (T.cuff 0) v.val| := by
    unfold lo; fun_prop
  have near : ∀ᶠ v : Sky in 𝓝 (move J P (line a (rank p) s)), |lo (T.cuff 0) v.val| < 0.6 := by
    refine cn.continuousAt.eventually_lt continuousAt_const ?_
    rw [onP,abs_zero]; norm_num
  filter_upwards [near] with v hv neg
  rw [(nP v hv.le).2 neg,←xp]
  exact d.symm

#print axioms beyond
end Labels
end
end Klein.Pants.Weave.Paving.Joint
