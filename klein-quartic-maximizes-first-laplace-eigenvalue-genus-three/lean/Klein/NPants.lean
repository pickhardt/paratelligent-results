import NLoop

/-! # Every field of the hexagon except the label on the far side
Combine the constructed shape with the separation of the lifts. -/
namespace Klein.Hex
open Real
noncomputable section

theorem roll_inv {n : Sp} (nn : lo n n = -1) (a : ℝ) (v : Sp) : roll n (-a) (roll n a v) = v := by
  have e : roll n (-a) (roll n a v) = v + (cosh a^2-sinh a^2-1) • v +
      ((cosh a-1)^2*(lo n n+1)*lo v n + (cosh a^2-sinh a^2-1)*lo v n) • n +
      (sinh a^2*(lo n n+1)) • v := by
    rw [roll,cosh_neg,sinh_neg]
    have l₁ : lo (roll n a v) n = cosh a*lo v n+(cosh a-1)*lo v n*lo n n := by
      have : lo (cr n v) n = 0 := by rw [lo_comm]; exact cr_self _ _
      simp only [roll,lo_add,lo_smul,this]; ring
    have l₂ : cr n (roll n a v) = cosh a • cr n v + sinh a • (lo v n • n - lo n n • v) := by
      have : cr n n = 0 := by ext <;> simp [cr] <;> ring
      have q : cr n (roll n a v) = cosh a • cr n v + ((cosh a-1)*lo v n) • cr n n +
          sinh a • cr n (cr n v) := by ext <;> simp [roll,cr] <;> ring
      rw [q,this,cr_cr,lo_comm n v]; module
    rw [l₁,l₂,roll]; module
  rw [e,nn,cosh_sq]; module

/-- Any two of the three axes are at most a seam apart. -/
theorem near {n m q : Sp} {h k r a b f : ℝ} (nn : lo n n = -1) (mm : lo m m = -1)
    (qq : lo q q = -1) (h0 : 0 < h) (k0 : 0 < k) (aa : a*a = 1) (bb : b*b = 1) (ff : f*f = 1)
    (hh : 3.62 ≤ cosh h ∧ cosh h ≤ 4.16) (hk : 3.62 ≤ cosh k ∧ cosh k ≤ 4.16)
    (hr : 3.62 ≤ cosh r ∧ cosh r ≤ 4.16) (apart : 1 ≤ |lo n m|)
    (rel : ∀ v, roll n (a*(2*h)) (roll m (b*(2*k)) v) = roll q (f*(2*r)) v) :
    |lo n m| ≤ 1.44 := by
  have NN : lo (a • n) (a • n) = -1 := by rw [lo_smul,lo_smul',nn]; linear_combination -aa
  have MM : lo (b • m) (b • m) = -1 := by rw [lo_smul,lo_smul',mm]; linear_combination -bb
  have QQ : lo (f • q) (f • q) = -1 := by rw [lo_smul,lo_smul',qq]; linear_combination -ff
  have ac : |lo (a • n) (b • m)| = |lo n m| := by
    have u {s : ℝ} (ss : s*s = 1) : |s| = 1 := by
      rcases mul_self_eq_one_iff.mp ss with e|e <;> simp [e]
    simp only [lo_smul,lo_smul',abs_mul,u aa,u bb,one_mul]
  have p := tr_two (a • n) (b • m) h k NN MM
  have e : (fun v => roll (a • n) (2*h) (roll (b • m) (2*k) v)) = roll (f • q) (2*r) := by
    funext v; rw [roll_sign bb,roll_sign aa,rel,roll_sign ff]
  rw [e,tr_roll _ _ QQ] at p
  obtain ⟨side,c1⟩ := select (ac ▸ apart) (sinh_pos_iff.mpr h0) (sinh_pos_iff.mpr k0) (cosh_sq h)
    (cosh_sq k) hh.1 hh.2 hk.1 hk.2 hr.1 hr.2 (z := cosh r) (by linear_combination -p/4)
  rw [←ac,abs_of_pos (one_pos.trans c1)]
  exact seam_short (sinh_pos_iff.mpr h0) (sinh_pos_iff.mpr k0) (cosh_sq h) (cosh_sq k)
    hh.1 hk.1 hr.2 side

/-- Unit normals, right angles and the three side lengths suffice. -/
theorem tile_ok {T : Tile} {x y z : ℝ} (cu : ∀ i, lo (T.cuff i) (T.cuff i) = -1)
    (su : ∀ i, lo (T.seam i) (T.seam i) = -1)
    (sq : ∀ i j, i.val+j.val ≠ 2 → lo (T.cuff i) (T.seam j) = 0)
    (op : ∀ i j, i.val+j.val = 2 → 0 < lo (T.cuff i) (T.seam j))
    (s₀ : lo (T.seam 0) (T.seam 1) = x) (s₁ : lo (T.seam 0) (T.seam 2) = y)
    (s₂ : lo (T.seam 1) (T.seam 2) = z) (hx : 3.62 ≤ x ∧ x ≤ 4.16) (hy : 3.62 ≤ y ∧ y ≤ 4.16)
    (hz : 3.62 ≤ z ∧ z ≤ 4.16) : T.Ok := by
  subst x y z
  refine ⟨cu,su,sq,?_,?_⟩
  · intro i j e
    have pos := op i j e
    have u := cu i
    have s := fun j => sq i j
    fin_cases i <;> fin_cases j <;> try (exact absurd e (by decide))
    · exact altitude (su 0) (su 1) (su 2) u (s 0 (by decide)) (s 1 (by decide)) pos hx.1 hx.2 hy.1 hz.1
    · exact altitude (su 0) (su 2) (su 1) u (s 0 (by decide)) (s 2 (by decide)) pos hy.1 hy.2 hx.1
        (by rw [lo_comm]; exact hz.1)
    · exact altitude (su 1) (su 2) (su 0) u (s 1 (by decide)) (s 2 (by decide)) pos hz.1 hz.2
        (by rw [lo_comm]; exact hx.1) (by rw [lo_comm]; exact hy.1)
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ne
      | exact hx.1
      | exact hy.1
      | exact hz.1
      | (rw [lo_comm]; exact hx.1)
      | (rw [lo_comm]; exact hy.1)
      | (rw [lo_comm]; exact hz.1)
end
end Klein.Hex

namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {J : Frames a} {c : Mark.L} {rank : ℕ → ℕ}

/-- The cuffs of a tile are lifts of the listed curves. -/
def Bounded (J : Frames a) (rank : ℕ → ℕ) (ix : Fin 3 → ℕ) (U : Hex.Tile) : Prop :=
  ∀ i, ∃ g, ∃ A : Axis J g (rank (ix i)), ∃ e : ℝ, e*e = 1 ∧ U.cuff i = e • A.N

theorem clear_tile (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l (rank i) < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path (rank i) r = C.path (rank j) s → i = j)
    {ix : Fin 3 → ℕ} (names : ∀ i, ix i ∈ c) {U : Hex.Tile} (ok : U.Ok)
    (near : ∀ i j, i ≠ j → lo (U.cuff i) (U.cuff j) ≤ 1.44) (hU : Bounded J rank ix U)
    {v : Sky} (inside : U.In v.val) : down a v ∈ away C rank c := by
  intro j hj s hs
  obtain ⟨f,hf⟩ := orbit J (u := line a (rank j) s) (v := v) (by rw [down_line,hs])
  obtain ⟨A⟩ := axis J f (rank j)
  refine ok.empty A.unit (unit_sky v) (up_sky v) (by rw [←hf]; exact A.on s) inside near fun i => ?_
  obtain ⟨g,B,e,ee,hB⟩ := hU i
  have pos := inside.1 i
  have miss : ∀ x y, move J f (line a (rank j) x) ≠ move J g (line a (rank (ix i)) y) := by
    intro x y hit
    have ij : j = ix i := by
      have := congrArg (down a) hit
      rw [down_move,down_move,down_line,down_line] at this
      exact apart j hj _ (names i) _ _ this
    subst ij
    obtain ⟨y',hy⟩ := one_curve sys (short _ hj) hit s
    rw [hB,lo_smul,←hf,hy,B.on,mul_zero] at pos
    exact lt_irrefl _ pos
  have := spread sys (short j hj) (short _ (names i)) A B miss
  rw [hB,lo_smul',abs_mul]
  have u : |e| = 1 := by rcases mul_self_eq_one_iff.mp ee with q|q <;> simp [q]
  rwa [u,one_mul]

theorem sign_cast {e : ℤ} (h : Mark.Sign e) : (e:ℝ)*e = 1 := by
  rcases h with r|r <;> subst r <;> norm_num

theorem Loop.hexagon {p k : ℕ} {P K : D.Γ} (L : Loop D c rank p k P K) (J : Frames a)
    (label : C.Point → Fin 4) (pant : Fin 4) (hp : p ∈ c) (hk : k ∈ c) (pk : p ≠ k)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l (rank i) < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path (rank i) r = C.path (rank j) s → i = j)
    (outside : ∀ T : Hex.Tile, T.Ok → (∀ v : Sky, T.In v.val → down a v ∈ away C rank c) →
      (∀ t, lo (T.cuff 0) (move J P (line a (rank p) t)).val = 0) →
      (∀ t, lo (T.cuff 1) (move J K (line a (rank k) t)).val = 0) →
      (∃ y : Sky, ∀ i, 0 < lo (T.seam i) y.val) →
      ∀ s, ∀ᶠ v : Sky in 𝓝 (move J P (line a (rank p) s)),
        lo (T.cuff 0) v.val < 0 → label (down a v) ≠ pant) :
    ∃ H : Hexagon J c rank label pant p k P K, H.third = L.third ∧
      0 < lo (H.T.cuff 0) (H.T.cuff 1) := by
  obtain ⟨A⟩ := axis J P (rank p)
  obtain ⟨B⟩ := axis J K (rank k)
  obtain ⟨E⟩ := axis J L.Q (rank L.third)
  have aα := sign_cast L.sα
  have aβ := sign_cast L.sβ
  have aγ := sign_cast L.sγ
  have w (i) (h : i ∈ c) := half_bounds (sys (rank i)) (short i h)
  have half (i : ℕ) : 0 < l i/2 := half_pos (C.positiveLength i)
  have dis {i j : ℕ} (hi : i ∈ c) (hj : j ∈ c) (ij : i ≠ j) (g h : D.Γ) (s t : ℝ) :
      move J g (line a (rank i) s) ≠ move J h (line a (rank j) t) := by
    intro hit
    have := congrArg (down a) hit
    rw [down_move,down_move,down_line,down_line] at this
    exact ij (apart i hi j hj _ _ this)
  have one {x : ℝ} (h : 1.22 ≤ x) : 1 ≤ x := by linarith only [h]
  have ab := one (spread sys (short _ hp) (short _ hk) A B (dis hp hk pk _ _))
  have ae := one (spread sys (short _ hp) (short _ L.mem) A E (dis hp L.mem L.other.symm _ _))
  have be := one (spread sys (short _ hk) (short _ L.mem) B E (dis hk L.mem L.diff.symm _ _))
  have dbl (e : ℤ) (i : ℕ) : (e:ℝ)*(2*(l i/2)) = e*l i := by ring
  have rel (v : Sp) : roll A.N (L.α*(2*(l (rank p)/2))) (roll B.N (L.β*(2*(l (rank k)/2))) v) =
      roll E.N (L.γ*(2*(l (rank L.third)/2))) v := by
    rw [dbl,dbl,dbl,←A.deck,←B.deck,←E.deck,←L.relation]
    exact (J.mul _ _ _).symm
  have rel₂ (v : Sp) : roll A.N ((-L.α:ℝ)*(2*(l (rank p)/2)))
      (roll E.N (L.γ*(2*(l (rank L.third)/2))) v) = roll B.N (L.β*(2*(l (rank k)/2))) v := by
    rw [←rel,neg_mul,roll_inv A.unit]
  have rel₃ (v : Sp) : roll B.N (L.β*(2*(l (rank k)/2)))
      (roll E.N ((-L.γ:ℝ)*(2*(l (rank L.third)/2))) v) = roll A.N ((-L.α:ℝ)*(2*(l (rank p)/2))) v := by
    have h := roll_inv A.unit (L.α*(2*(l (rank p)/2)))
      (roll B.N (L.β*(2*(l (rank k)/2))) (roll E.N ((-L.γ:ℝ)*(2*(l (rank L.third)/2))) v))
    rw [rel] at h
    rw [←h,neg_mul,neg_mul]
    congr 1
    have := roll_inv E.unit (-(L.γ*(2*(l (rank L.third)/2)))) v
    rwa [neg_neg] at this
  obtain ⟨S⟩ := shape A.unit B.unit E.unit (half _) (half _) aα aβ aγ (w p hp) (w k hk)
    (w _ L.mem) ab rel
  have n₁ := Hex.near A.unit B.unit E.unit (half _) (half _) aα aβ aγ (w p hp) (w k hk)
    (w _ L.mem) ab rel
  have n₂ := Hex.near A.unit E.unit B.unit (half _) (half _) (by linear_combination aα) aγ aβ
    (w p hp) (w _ L.mem) (w k hk) ae rel₂
  have n₃ := Hex.near B.unit E.unit A.unit (half _) (half _) aβ (by linear_combination aγ)
    (by linear_combination aα) (w k hk) (w _ L.mem) (w p hp) be rel₃
  obtain ⟨T,o,e,ee,c₀,⟨e₁,ee₁,c₁⟩,⟨e₂,ee₂,c₂⟩,face,oo,o0,no,so,nx,cu,su,sq,op,s₀,s₁,s₂,ah,r₀,r₁⟩ := S
  have wall (i : Fin 3) (v : Sky) : lo (T.cuff i) v.val = 0 ↔
      ∃ s, v = move J (![P,K,L.Q] i) (line a (rank (![p,k,L.third] i)) s) := by
    have z {e : ℝ} (h : e*e = 1) : e ≠ 0 := by rintro rfl; norm_num at h
    fin_cases i
    · change lo (T.cuff 0) _ = 0 ↔ ∃ s, v = move J P (line a (rank p) s)
      rw [c₀,lo_smul,mul_eq_zero,or_iff_right (z ee)]; exact A.wall v
    · change lo (T.cuff 1) _ = 0 ↔ ∃ s, v = move J K (line a (rank k) s)
      rw [c₁,lo_smul,mul_eq_zero,or_iff_right (z ee₁)]; exact B.wall v
    · change lo (T.cuff 2) _ = 0 ↔ ∃ s, v = move J L.Q (line a (rank L.third) s)
      rw [c₂,lo_smul,mul_eq_zero,or_iff_right (z ee₂)]; exact E.wall v
  obtain ⟨foot,hfoot⟩ := (wall 0 ⟨o,oo,o0⟩).mp no
  have hfoot : o = (move J P (line a (rank p) foot)).val := congrArg Subtype.val hfoot
  have An : lo A.N o = 0 := by rw [hfoot]; exact A.on _
  have An' : lo o A.N = 0 := by rw [lo_comm]; exact An
  have at_ (s : ℝ) : (move J P (line a (rank p) s)).val =
      cosh (s-foot) • o + sinh (s-foot) • cr A.N o := by
    have := A.slide foot (s-foot)
    rw [add_sub_cancel,←hfoot] at this
    rw [this]; simp only [roll,An']; module
  have lin (t : ℝ) : cosh (L.α*t) = cosh t ∧ sinh (L.α*t) = L.α*sinh t := by
    rcases L.sα with h|h <;> rw [h] <;> simp
  have orient : lo (T.seam 0) (cr A.N o) = L.α := by
    have h := congrArg (lo (T.seam 0)) (r₀ o)
    have on : lo o (T.seam 0) = 0 := by rw [lo_comm]; exact so
    have os : lo o (T.seam 1) = sinh (l (rank p)/2) := by
      rw [nx,Hex.far,lo_sub',lo_smul',lo_smul',oo,on]; ring
    rw [flip_fix on,flip_eq,lo_add',lo_smul',s₀,so,os] at h
    simp only [roll,An',(lin _).1,(lin _).2,lo_add',lo_smul',so,sinh_two_mul] at h
    have p₁ := sinh_pos_iff.mpr (half (rank p))
    have p₂ := cosh_pos (l (rank p)/2)
    have : (L.α:ℝ)*lo (T.seam 0) (cr A.N o) = 1 := by
      apply mul_right_cancel₀ (mul_pos (mul_pos two_pos p₁) p₂).ne'
      linear_combination -h
    linear_combination (L.α:ℝ)*this - lo (T.seam 0) (cr A.N o)*aα
  have feet₀ (s : ℝ) : lo (T.seam 0) (move J P (line a (rank p) s)).val = sinh (L.α*(s-foot)) := by
    rw [at_,lo_add',lo_smul',lo_smul',so,orient,(lin _).2]; ring
  have feet₁ (s : ℝ) : lo (T.seam 1) (move J P (line a (rank p) s)).val =
      sinh (l (rank p)/2-L.α*(s-foot)) := by
    have oc : lo o (cr A.N o) = 0 := cr_right _ _
    rw [nx,Hex.far,lo_sub,lo_smul,lo_smul,feet₀,at_,lo_add',lo_smul',lo_smul',oo,oc,
      sinh_sub (l (rank p)/2),(lin _).1]; ring
  have rollP (v : Sp) : (J.T (P*D.axis (rank p)^L.α*P⁻¹)).L v =
      Hex.flip (T.seam 1) (Hex.flip (T.seam 0) v) := by rw [r₀,A.deck,dbl]
  have rollK (v : Sp) : (J.T (K*D.axis (rank k)^(-L.β)*K⁻¹)).L v =
      Hex.flip (T.seam 2) (Hex.flip (T.seam 0) v) := by
    rw [r₁,B.deck,dbl]; congr 1; push_cast; ring
  have near (i j : Fin 3) (ij : i ≠ j) : lo (T.cuff i) (T.cuff j) ≤ 1.44 := by
    have u {s t x : ℝ} (ss : s*s = 1) (tt : t*t = 1) (h : |x| ≤ 1.44) : s*(t*x) ≤ 1.44 := by
      have b := abs_le.mp h
      rcases mul_self_eq_one_iff.mp ss with q|q <;> rcases mul_self_eq_one_iff.mp tt with q'|q' <;>
        rw [q,q'] <;> linarith only [b.1,b.2]
    have m₁ : lo (T.cuff 0) (T.cuff 1) ≤ 1.44 := by rw [c₀,c₁,lo_smul,lo_smul']; exact u ee ee₁ n₁
    have m₂ : lo (T.cuff 0) (T.cuff 2) ≤ 1.44 := by rw [c₀,c₂,lo_smul,lo_smul']; exact u ee ee₂ n₂
    have m₃ : lo (T.cuff 1) (T.cuff 2) ≤ 1.44 := by rw [c₁,c₂,lo_smul,lo_smul']; exact u ee₁ ee₂ n₃
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact m₁
      | exact m₂
      | exact m₃
      | (rw [lo_comm]; exact m₁)
      | (rw [lo_comm]; exact m₂)
      | (rw [lo_comm]; exact m₃)
  have names (i : Fin 3) : ![p,k,L.third] i ∈ c := by
    fin_cases i <;> first | exact hp | exact hk | exact L.mem
  have ok := tile_ok cu su sq op s₀ s₁ s₂ (w p hp) (w k hk) (w _ L.mem)
  have bT : Bounded J rank ![p,k,L.third] T := by
    intro i; fin_cases i
    · exact ⟨P,A,e,ee,c₀⟩
    · exact ⟨K,B,e₁,ee₁,c₁⟩
    · exact ⟨L.Q,E,e₂,ee₂,c₂⟩
  let γ := P*D.axis (rank p)^L.α*P⁻¹
  have bT' : Bounded J rank ![p,k,L.third] (T.turn 0) := by
    intro i; fin_cases i
    · exact ⟨P,A,e,ee,(flip_fix (sq 0 0 (by decide))).trans c₀⟩
    · exact ⟨K,B,e₁,ee₁,(flip_fix (sq 1 0 (by decide))).trans c₁⟩
    · obtain ⟨F⟩ := axis J (γ⁻¹*L.Q) (rank L.third)
      obtain ⟨f,ff,hf⟩ := F.same ((ok.turn 0).cuff 2) (fun s => by
        have q := (J.T γ).inner ((T.turn 0).cuff 2) (move J (γ⁻¹*L.Q) (line a (rank L.third) s)).val
        have back : (J.T γ).L (move J (γ⁻¹*L.Q) (line a (rank L.third) s)).val =
            (move J L.Q (line a (rank L.third) s)).val := by
          change (move J γ (move J (γ⁻¹*L.Q) _)).val = _
          rw [←move_mul,mul_inv_cancel_left]
        rw [back,rollP] at q
        change lo (Hex.flip _ (Hex.flip _ (Hex.flip _ _))) _ = lo _ _ at q
        rw [flip_twice (su 0),flip_fix (sq 2 1 (by decide))] at q
        exact q.symm.trans ((wall 2 _).mpr ⟨s,rfl⟩))
      exact ⟨_,F,f,ff,hf⟩
  have near' (i j : Fin 3) (ij : i ≠ j) : lo ((T.turn 0).cuff i) ((T.turn 0).cuff j) ≤ 1.44 := by
    change lo (Hex.flip _ _) (Hex.flip _ _) ≤ _
    rw [flip_flip (su 0)]; exact near i j ij
  exact ⟨{
    third := L.third, mem := L.mem, diff := L.diff, Q := L.Q, T := T
    cuffUnit := cu, seamUnit := su, square := sq, opposite := op
    side₀ := s₀, side₁ := s₁, side₂ := s₂, wall := wall
    sense := L.α, unit := L.sα, foot := foot, feet₀ := feet₀, feet₁ := feet₁
    ahead := fun s => ah _ (unit_sky _) (up_sky _) ((wall 0 _).mpr ⟨s,rfl⟩)
    turn := -L.β, rollP := rollP, rollK := rollK
    clear := fun v h => h.elim (clear_tile sys short apart names ok near bT)
      (clear_tile sys short apart names (ok.turn 0) near' bT')
    outside := outside T ok (fun v h => clear_tile sys short apart names ok near bT h)
      (fun t => (wall 0 _).mpr ⟨t,rfl⟩) (fun t => (wall 1 _).mpr ⟨t,rfl⟩) (by
        have h₄ : 0 < l (rank p)/4 := by linarith only [half (rank p)]
        have e : (L.α:ℝ)*(foot+L.α*(l (rank p)/4)-foot) = l (rank p)/4 := by
          linear_combination (l (rank p)/4)*aα
        refine ⟨move J P (line a (rank p) (foot+L.α*(l (rank p)/4))),fun i => ?_⟩
        fin_cases i
        · change 0 < lo (T.seam 0) _
          rw [feet₀,e]; exact sinh_pos_iff.mpr h₄
        · change 0 < lo (T.seam 1) _
          rw [feet₁,e]; exact sinh_pos_iff.mpr (by linarith only [h₄])
        · exact (ah _ (unit_sky _) (up_sky _) ((wall 0 _).mpr ⟨_,rfl⟩)).2.2) },rfl,face⟩

#print axioms Loop.hexagon
end
end Klein.Pants.Weave.Paving.Joint
