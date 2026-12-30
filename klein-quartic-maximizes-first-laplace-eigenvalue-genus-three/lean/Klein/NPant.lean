import NTriple

/-! # The four pairs of pants
One relation between the boundary loops of a pair of pants gives its three
lifted cuffs, inward normals, feet, seams and boundary translations. The
handedness is made the same for all pairs of pants. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

/-- Side s of the pair of pants v lies on this cuff. -/
def cuffOf (c : Mark.L) (v : Fin 4) (s : Fin 3) : ℕ := name c (edgeAt v s).val

/-- A covering motion that fixes the plane is trivial. -/
theorem faithful (J : Frames a) {g : D.Γ} (h : ∀ v, (J.T g).L v = v) : g = 1 := by
  obtain ⟨b,e⟩ := D.power g
  obtain ⟨A⟩ := axis J b (D.root g)
  have k := A.deck (D.laps g)
  rw [←e] at k
  let o := (move J b (line a (D.root g) 0))
  have t := congrArg (lo o.val) ((h o.val).symm.trans (k o.val))
  have on : lo o.val A.N = 0 := by rw [lo_comm]; exact A.on 0
  rw [roll,on,lo_add',lo_add',lo_smul',lo_smul',lo_smul',on,cr_right,unit_sky o] at t
  have z : cosh (D.laps g*l (D.root g)) = 1 := by linear_combination -t
  have z' : D.laps g*l (D.root g) = 0 := by
    by_contra h
    exact (one_lt_cosh.mpr h).ne' z
  have m : (D.laps g : ℝ) = 0 := (mul_eq_zero.mp z').resolve_right (C.positiveLength _).ne'
  rw [e,Int.cast_eq_zero.mp m,zpow_zero,mul_one,mul_inv_cancel]

theorem same_motion (J : Frames a) {g h : D.Γ} (e : ∀ v, (J.T g).L v = (J.T h).L v) : g = h := by
  have : h⁻¹*g = 1 := faithful J fun v => by
    rw [J.mul,e,←J.mul,inv_mul_cancel]; exact J.one v
  exact (inv_mul_eq_one.mp this).symm

/-- Three inward normals of one lifted pair of pants. -/
structure Normals (J : Frames a) (label : C.Point → Fin 4) (pant : Fin 4) (r : Fin 3 → ℕ) where
  G : Fin 3 → D.Γ
  ν : Fin 3 → Sp
  unit : ∀ s, lo (ν s) (ν s) = -1
  far : ∀ s, 1 < lo (ν (s+1)) (ν s)
  on : ∀ s t, lo (ν s) (move J (G s) (line a (r s) t)).val = 0
  len : ∀ s, lo (ν (s+2)) (ν (s+1))+lo (ν (s+2)) (ν s)*lo (ν (s+1)) (ν s) =
    cosh (l (r s)/2)*(√(lo (ν (s+2)) (ν s)^2-1)*√(lo (ν (s+1)) (ν s)^2-1))
  y : Sky
  seen : ∀ s, 0 ≤ lo (ν s) y.val ∧ 0 < lo (ν s) y.val+lo (ν (s+1)) y.val
  side : ∀ s, ∀ v : Sky, |lo (ν s) v.val| ≤ 0.6 → 0 < lo (ν s) v.val → label (down a v) = pant

theorem three (s : Fin 3) : s+1+2 = s ∧ s+2+1 = s ∧ s+1+1 = s+2 ∧ s+2+2 = s+1 := by
  fin_cases s <;> decide

/-- A pair of pants with one handedness. The foot f₀ is on the seam to the
previous cuff and f₁ on the seam to the next one. -/
structure Pant (J : Frames a) (label : C.Point → Fin 4) (pant : Fin 4) (r : Fin 3 → ℕ) where
  G : Fin 3 → D.Γ
  δ : Fin 3 → ℤ
  sign : ∀ s, Mark.Sign (δ s)
  ν : Fin 3 → Sp
  f₀ : Fin 3 → Sp
  f₁ : Fin 3 → Sp
  w : Fin 3 → ℝ
  pos : ∀ s, 0 ≤ w s
  spot₀ : ∀ s, Spot (f₀ s) (ν s)
  spot₁ : ∀ s, Spot (f₁ s) (ν s)
  turn : ∀ s, f₁ s = roll (ν s) (-(l (r s)/2)) (f₀ s)
  step₁ : ∀ s, f₀ (s+1) = cosh (w s) • f₁ s-sinh (w s) • ν s
  step₂ : ∀ s, ν (s+1) = sinh (w s) • f₁ s-cosh (w s) • ν s
  loop : ∀ s v, (J.T (G s*D.axis (r s)^δ s*(G s)⁻¹)).L v = roll (ν s) (-l (r s)) v
  relation : (G 2*D.axis (r 2)^δ 2*(G 2)⁻¹)*(G 1*D.axis (r 1)^δ 1*(G 1)⁻¹)*
    (G 0*D.axis (r 0)^δ 0*(G 0)⁻¹) = 1
  on : ∀ s t, lo (ν s) (move J (G s) (line a (r s) t)).val = 0
  side : ∀ s, ∀ v : Sky, |lo (ν s) v.val| ≤ 0.6 → 0 < lo (ν s) v.val → label (down a v) = pant

/-- Reflect the third cuff in the seam between the first two. -/
theorem Normals.turned {pant : Fin 4} {r : Fin 3 → ℕ} (N : Normals J label pant r)
    (mir : ∃ m : D.Γ, (J.T m).L (N.ν 2) = Hex.flip (cr (N.ν 1) (leg (N.ν 0) (N.ν 1))) (N.ν 2))
    (yo : lo (N.y.val) (cr (N.ν 1) (leg (N.ν 0) (N.ν 1))) = 0) :
    ∃ N' : Normals J label pant r, vol (N'.ν 0) (N'.ν 1) (N'.ν 2) = -vol (N.ν 0) (N.ν 1) (N.ν 2) := by
  obtain ⟨m,hm⟩ := mir
  have far₀ : 1 < lo (N.ν 0) (N.ν 1) := by rw [lo_comm]; exact N.far 0
  obtain ⟨ss,s₀,s₁,V⟩ := mirror (z := N.ν 2) (N.unit 0) (N.unit 1) far₀
  set s := cr (N.ν 1) (leg (N.ν 0) (N.ν 1))
  let ν' : Fin 3 → Sp := ![N.ν 0,N.ν 1,Hex.flip s (N.ν 2)]
  have e₂ : lo (Hex.flip s (N.ν 2)) (Hex.flip s (N.ν 2)) = lo (N.ν 2) (N.ν 2) := flip_flip ss _ _
  have gram (i j : Fin 3) : lo (ν' i) (ν' j) = lo (N.ν i) (N.ν j) := by
    have a₀ (u : Sp) (h : lo u s = 0) : lo u (Hex.flip s (N.ν 2)) = lo u (N.ν 2) := by
      rw [flip_eq,lo_add',lo_smul',h]; ring
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact e₂
      | exact a₀ _ s₀
      | exact a₀ _ s₁
      | (exact (lo_comm _ _).trans ((a₀ _ s₀).trans (lo_comm _ _)))
      | (exact (lo_comm _ _).trans ((a₀ _ s₁).trans (lo_comm _ _)))
  have yy (i : Fin 3) : lo (ν' i) N.y.val = lo (N.ν i) N.y.val := by
    fin_cases i <;> first
      | rfl
      | (change lo (Hex.flip s (N.ν 2)) _ = _
         rw [flip_eq,Hex.lo_add,Hex.lo_smul,lo_comm s,yo,mul_zero,add_zero]; rfl)
  have moved (v : Sky) : lo (Hex.flip s (N.ν 2)) (move J m v).val = lo (N.ν 2) v.val := by
    rw [←hm]; exact (J.T m).inner _ _
  refine ⟨{
    G := ![N.G 0,N.G 1,m*N.G 2], ν := ν'
    unit := fun i => (gram i i).trans (N.unit i)
    far := fun i => by rw [gram]; exact N.far i
    on := ?_, len := fun i => by simp only [gram]; exact N.len i
    y := N.y, seen := fun i => by rw [yy,yy]; exact N.seen i
    side := ?_ },V⟩
  · intro i t
    fin_cases i
    · exact N.on 0 t
    · exact N.on 1 t
    · change lo (Hex.flip s (N.ν 2)) (move J (m*N.G 2) _).val = 0
      rw [move_mul,moved]; exact N.on 2 t
  · intro i v
    fin_cases i
    · exact N.side 0 v
    · exact N.side 1 v
    · intro h₁ h₂
      change |lo (Hex.flip s (N.ν 2)) v.val| ≤ 0.6 at h₁
      change 0 < lo (Hex.flip s (N.ν 2)) v.val at h₂
      have e : v = move J m (move J m⁻¹ v) := by rw [←move_mul,mul_inv_cancel,move_one]
      rw [e,moved] at h₁ h₂
      rw [e,down_move]
      exact N.side 2 _ h₁ h₂

theorem Normals.pant {pant : Fin 4} {r : Fin 3 → ℕ} (N : Normals J label pant r)
    (V : vol (N.ν 0) (N.ν 1) (N.ν 2) < 0) : Nonempty (Pant J label pant r) := by
  have back (s : Fin 3) : 1 < lo (N.ν (s+2)) (N.ν s) := by
    have := N.far (s+2)
    rw [(three s).2.1,lo_comm] at this; exact this
  have V' (s : Fin 3) : vol (N.ν (s+2)) (N.ν s) (N.ν (s+1)) < 0 := by
    have cyc (x n z : Sp) : vol z x n = vol x n z ∧ vol n z x = vol x n z := by
      constructor <;> simp only [vol] <;> ring
    fin_cases s
    · exact (cyc _ _ _).1.trans_lt V
    · exact V
    · exact (cyc _ _ _).2.trans_lt V
  have hf (s : Fin 3) : 0 < l (r s)/2 := half_pos (C.positiveLength _)
  have T (s) := half (N.unit _) (N.unit s) (N.unit _) (back s) (N.far s) (hf s) (V' s) (N.len s)
  choose w w₀ _ w₁ w₂ using fun s => cross_over (N.far s)
  have sg (s : Fin 3) : ∃ δ : ℤ, Mark.Sign δ ∧
      ∀ v, (J.T (N.G s*D.axis (r s)^δ*(N.G s)⁻¹)).L v = roll (N.ν s) (-l (r s)) v := by
    obtain ⟨A⟩ := axis J (N.G s) (r s)
    obtain ⟨e,ee,h⟩ := A.same (N.unit s) (N.on s)
    rcases mul_self_eq_one_iff.mp ee with rfl|rfl
    · refine ⟨-1,Or.inr rfl,fun v => ?_⟩
      rw [A.deck,h,one_smul]; congr 1; push_cast; ring
    · refine ⟨1,Or.inl rfl,fun v => ?_⟩
      rw [A.deck,h,roll_sign (by norm_num)]; congr 1; push_cast; ring
  choose δ sδ hδ using sg
  let σ : Fin 3 → Sp := fun s => cr (N.ν s) (leg (N.ν (s+1)) (N.ν s))
  have B (s : Fin 3) (v : Sp) : (J.T (N.G s*D.axis (r s)^δ s*(N.G s)⁻¹)).L v =
      Hex.flip (σ s) (Hex.flip (σ (s+2)) v) := by
    rw [hδ,show -l (r s) = -(2*(l (r s)/2)) by ring,
      ←boundary (N.unit _) (N.unit s) (back s) (T s) v]
    have : cr (N.ν s) (leg (N.ν (s+2)) (N.ν s)) = -σ (s+2) := by
      simp only [σ]; rw [(three s).2.1]; exact same_seam _ _
    rw [this,flip_neg]
  have ss (s : Fin 3) : lo (σ s) (σ s) = -1 :=
    cr_unit (N.unit s) (leg_unit (N.unit _) (N.unit s) (N.far s)) (leg_on (N.unit s))
  refine ⟨{
    G := N.G, δ := δ, sign := sδ, ν := N.ν
    f₀ := fun s => leg (N.ν (s+2)) (N.ν s), f₁ := fun s => leg (N.ν (s+1)) (N.ν s)
    w := w, pos := w₀, turn := T, loop := hδ, on := N.on, side := N.side
    spot₀ := fun s => leg_spot (N.unit _) (N.unit s) (back s) N.y (N.seen s).1 (by
      have := (N.seen (s+2)).2; rwa [(three s).2.1] at this)
    spot₁ := fun s => leg_spot (N.unit _) (N.unit s) (N.far s) N.y (N.seen s).1 (by
      have := (N.seen s).2; linarith only [this])
    step₁ := fun s => by rw [(three s).1]; exact w₁ s
    step₂ := w₂, relation := ?_ }⟩
  refine faithful J fun v => ?_
  rw [J.mul,J.mul,B,B,B]
  change Hex.flip (σ 2) (Hex.flip (σ 1) (Hex.flip (σ 1) (Hex.flip (σ 0) (Hex.flip (σ 0) (Hex.flip (σ 2) v))))) = v
  rw [flip_twice (ss 1),flip_twice (ss 0),flip_twice (ss 2)]

/-- All three sides of the hexagon carry the label of its interior. -/
theorem Labels.inside (L : Labels J c rank label) (n : Primitive.Named g c q) {r : Fin 3 → ℕ}
    (hr : ∀ i, r i ∈ c) (ne : r 0 ≠ r 1) {pant : Fin 4} (vr : ∀ i, r i ∈ vertexCuffs c pant)
    {G : Fin 3 → D.Γ} {T : Hex.Tile} (ok : T.Ok) (clear : ∀ v : Sky, T.In v.val → down a v ∈ away C rank c)
    (on : ∀ i t, lo (T.cuff i) (move J (G i) (line a (rank (r i)) t)).val = 0)
    (y : Sky) (hy : ∀ i, 0 < lo (T.seam i) y.val) (i : Fin 3) (v : Sky)
    (h₁ : |lo (T.cuff i) v.val| ≤ 0.6) (h₂ : 0 < lo (T.cuff i) v.val) : label (down a v) = pant := by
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
  have near (i : Fin 3) : ∃ u : Sky, T.In u.val ∧ lo (T.cuff i) u.val ≤ 0.6 := by
    fin_cases i
    · obtain ⟨t₀,t₁⟩ := small (ok.high 0 2 rfl)
      obtain ⟨u,hu,b,_⟩ := tile_point ok y hy one_pos one_pos t₀ le_rfl (min_le_left _ _)
        (Or.inl ⟨rfl,rfl⟩)
      exact ⟨u,hu,b.trans t₁⟩
    · obtain ⟨r₀,r₁⟩ := small (ok.high 1 1 rfl)
      obtain ⟨w,hw,_,b⟩ := tile_point ok y hy one_pos r₀ one_pos (min_le_left _ _) le_rfl
        (Or.inr ⟨rfl,rfl⟩)
      exact ⟨w,hw,b.trans r₁⟩
    · let T' : Hex.Tile := ⟨fun i => T.cuff (Fin.rev i),fun i => T.seam (Fin.rev i)⟩
      have two (i j : Fin 3) : (Fin.rev i).val+(Fin.rev j).val = 2 ↔ i.val+j.val = 2 := by
        fin_cases i <;> fin_cases j <;> decide
      have ok' : T'.Ok := ⟨fun i => ok.cuff _,fun i => ok.seam _,
        fun i j h => ok.square _ _ (fun e => h ((two i j).mp e)),
        fun i j h => ok.high _ _ ((two i j).mpr h),
        fun i j h => ok.wide _ _ (fun e => h (Fin.rev_injective e))⟩
      obtain ⟨t₀,t₁⟩ := small (ok'.high 0 2 rfl)
      obtain ⟨u,hu,b,_⟩ := tile_point ok' y (fun i => hy _) one_pos one_pos t₀ le_rfl (min_le_left _ _)
        (Or.inl ⟨rfl,rfl⟩)
      refine ⟨u,⟨fun i => ?_,fun i => ?_⟩,b.trans t₁⟩
      · have := hu.1 (Fin.rev i)
        change 0 < lo (T.cuff (Fin.rev (Fin.rev i))) _ at this
        rwa [Fin.rev_rev] at this
      · have := hu.2 (Fin.rev i)
        change 0 ≤ lo (T.seam (Fin.rev (Fin.rev i))) _ at this
        rwa [Fin.rev_rev] at this
  choose u hu bu using near
  choose x z d e₁ _ nr using fun i => L.around (hr i) (G i) (ok.cuff i) (on i)
  have at_ (i) : label (down a (u i)) = x i :=
    (nr i (u i) (by rw [abs_of_pos ((hu i).1 i)]; exact bu i)).1 ((hu i).1 i)
  have all (i j) : x i = x j := (at_ i).symm.trans ((const (hu i) (hu j)).trans (at_ j))
  rw [(nr i v h₁).1 h₂,all i 0]
  exact meet_once n _ (hr 0) _ (hr 1) ne _ _ (e₁ 0) (all 1 0 ▸ e₁ 1) (vr 0) (vr 1)

def Sided (c : Mark.L) : Prop := ∀ v : Fin 4, (∀ s, cuffOf c v s ∈ c ∧ cuffOf c v s ∈ vertexCuffs c v) ∧
  ∀ s, cuffOf c v s ≠ cuffOf c v (s+1)
instance (c : Mark.L) : Decidable (Sided c) := by unfold Sided; infer_instance
theorem sided (n : Primitive.Named g c q) : Sided c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- The loop relation of a pair of pants determines all of its geometry. -/
theorem Loop.pant (L : Labels J c rank label) (n : Primitive.Named g c q) {v : Fin 4}
    {P K : D.Γ} (H : Loop D c rank (cuffOf c v 0) (cuffOf c v 1) P K) (h₃ : H.third = cuffOf c v 2)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l (rank i) < 4.19)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path (rank i) r = C.path (rank j) s → i = j) :
    Nonempty (Pant J label v fun s => rank (cuffOf c v s)) := by
  obtain ⟨mem,ne⟩ := sided n v
  let r := cuffOf c v
  obtain ⟨X,e₃,face⟩ := H.hexagon J (fun _ => 0) 1 (mem 0).1 (mem 1).1 (ne 0) sys short apart
    (fun _ _ _ _ _ _ _ => Eventually.of_forall fun _ _ => by simp)
  have e₃ : X.third = r 2 := e₃.trans h₃
  have ok := X.ok sys (short _ (mem 0).1) (short _ (mem 1).1) (short _ X.mem)
  let G : Fin 3 → D.Γ := ![P,K,X.Q]
  have rk (i : Fin 3) : ![cuffOf c v 0,cuffOf c v 1,X.third] i = r i := by
    fin_cases i <;> first | rfl | exact e₃
  have on (i : Fin 3) (t : ℝ) : lo (X.T.cuff i) (move J (G i) (line a (rank (r i)) t)).val = 0 :=
    (X.wall i _).mpr ⟨t,by rw [rk]⟩
  have big (i j : Fin 3) (ij : r i ≠ r j) : 1.22 ≤ |lo (X.T.cuff i) (X.T.cuff j)| := by
    obtain ⟨A⟩ := axis J (G i) (rank (r i))
    obtain ⟨B⟩ := axis J (G j) (rank (r j))
    obtain ⟨e,ee,he⟩ := A.same (X.cuffUnit i) (on i)
    obtain ⟨f,ff,hf⟩ := B.same (X.cuffUnit j) (on j)
    have b := spread sys (short _ (mem i).1) (short _ (mem j).1) A B (fun s t hit => by
      have := congrArg (down a) hit
      rw [down_move,down_move,down_line,down_line] at this
      exact ij (apart _ (mem i).1 _ (mem j).1 _ _ this))
    have one {e : ℝ} (h : e*e = 1) : |e| = 1 := by
      rcases mul_self_eq_one_iff.mp h with rfl|rfl <;> simp
    rw [he,hf,Hex.lo_smul,Hex.lo_smul',abs_mul,abs_mul,one ee,one ff,one_mul,one_mul]
    exact b
  have r₂₀ : r 2 ≠ r 0 := ne 2
  have sq (i j) (h) := X.square i j h
  have op (i j) (h) := X.opposite i j h
  have cp (h : ℝ) := cosh_pos h
  obtain ⟨n₀,n₁,n₂,V⟩ := facing (X.cuffUnit 0) (X.cuffUnit 1) (X.cuffUnit 2) (big 0 1 (ne 0))
    (big 0 2 r₂₀.symm) (big 1 2 (ne 1)) face (sq 0 0 (by decide)) (sq 1 0 (by decide))
    (op 2 0 rfl) (sq 0 1 (by decide)) (sq 2 1 (by decide)) (op 1 1 rfl) (sq 1 2 (by decide))
    (sq 2 2 (by decide)) (op 0 2 rfl) (by rw [X.side₀]; exact cp _) (by rw [X.side₁]; exact cp _)
    (by rw [X.side₂]; exact cp _)
  have n₀' : 1 < lo (X.T.cuff 1) (X.T.cuff 0) := by rw [lo_comm]; exact n₀
  have n₁' : 1 < lo (X.T.cuff 2) (X.T.cuff 0) := by rw [lo_comm]; exact n₁
  have n₂' : 1 < lo (X.T.cuff 2) (X.T.cuff 1) := by rw [lo_comm]; exact n₂
  let y := move J P (line a (rank (r 0)) X.foot)
  have y₀ : lo (X.T.cuff 0) y.val = 0 := on 0 _
  have y₁ := X.ahead X.foot
  let N : Normals J label v (fun s => rank (r s)) := {
    G := G, ν := X.T.cuff, unit := X.cuffUnit, on := on, y := y
    far := fun s => by fin_cases s <;> assumption
    len := fun s => by
      fin_cases s
      · exact side_length (X.cuffUnit 2) (X.cuffUnit 0) (X.cuffUnit 1) n₁' n₀' n₂' (X.seamUnit 1)
          (X.seamUnit 0) (sq 2 1 (by decide)) (sq 0 1 (by decide)) (sq 1 0 (by decide))
          (sq 0 0 (by decide)) (by rw [lo_comm]; exact X.side₀)
      · exact side_length (X.cuffUnit 0) (X.cuffUnit 1) (X.cuffUnit 2) n₀ n₂' n₁ (X.seamUnit 0)
          (X.seamUnit 2) (sq 0 0 (by decide)) (sq 1 0 (by decide)) (sq 2 2 (by decide))
          (sq 1 2 (by decide)) X.side₁
      · exact side_length (X.cuffUnit 1) (X.cuffUnit 2) (X.cuffUnit 0) n₂ n₁ n₀' (X.seamUnit 2)
          (X.seamUnit 1) (sq 1 2 (by decide)) (sq 2 2 (by decide)) (sq 0 1 (by decide))
          (sq 2 1 (by decide)) (by rw [lo_comm,X.side₂,e₃]; rfl)
    seen := fun s => by
      fin_cases s
      · refine ⟨y₀.ge,?_⟩
        change 0 < lo (X.T.cuff 0) y.val+lo (X.T.cuff 1) y.val
        rw [y₀,zero_add]; exact y₁.1
      · exact ⟨y₁.1.le,add_pos y₁.1 y₁.2.1⟩
      · refine ⟨y₁.2.1.le,?_⟩
        change 0 < lo (X.T.cuff 2) y.val+lo (X.T.cuff 0) y.val
        rw [y₀,add_zero]; exact y₁.2.1
    side := by
      have ee : (X.sense:ℝ)*X.sense = 1 := sign_cast X.unit
      have h₄ : 0 < l (rank (r 0))/4 := by linarith only [C.positiveLength (rank (r 0))]
      have e : (X.sense:ℝ)*(X.foot+X.sense*(l (rank (r 0))/4)-X.foot) = l (rank (r 0))/4 := by
        linear_combination (l (rank (r 0))/4)*ee
      refine L.inside n (fun i => (mem i).1) (ne 0) (fun i => (mem i).2) ok
        (fun v h => X.clear v (Or.inl h)) on
        (move J P (line a (rank (r 0)) (X.foot+X.sense*(l (rank (r 0))/4)))) fun i => ?_
      fin_cases i
      · change 0 < lo (X.T.seam 0) _
        rw [X.feet₀,e]; exact sinh_pos_iff.mpr h₄
      · change 0 < lo (X.T.seam 1) _
        rw [X.feet₁,e]; exact sinh_pos_iff.mpr (by linarith only [h₄])
      · exact (X.ahead _).2.2 }
  rcases lt_or_gt_of_ne V with neg|pos
  · exact N.pant neg
  have ms := mirror (z := N.ν 2) (N.unit 0) (N.unit 1) n₀
  have par : ∃ k : ℝ, X.T.seam 0 = k • cr (N.ν 1) (leg (N.ν 0) (N.ν 1)) := by
    have p := parallel (X.cuffUnit 0) (X.cuffUnit 1) (n₀.trans_le (le_abs_self _))
      (sq 0 0 (by decide)) (sq 1 0 (by decide))
    have p' := parallel (X.cuffUnit 0) (X.cuffUnit 1) (n₀.trans_le (le_abs_self _)) ms.2.1 ms.2.2.1
    set k := lo (X.T.seam 0) (cr (X.T.cuff 0) (X.T.cuff 1))/(1-lo (X.T.cuff 0) (X.T.cuff 1)^2)
    set m := lo (cr (N.ν 1) (leg (N.ν 0) (N.ν 1))) (cr (X.T.cuff 0) (X.T.cuff 1))/
      (1-lo (X.T.cuff 0) (X.T.cuff 1)^2)
    have m₀ : m ≠ 0 := by
      intro h
      rw [h,zero_smul] at p'
      have := ms.1
      rw [show cr (N.ν 1) (leg (N.ν 0) (N.ν 1)) = 0 from p'] at this
      norm_num [lo] at this
    refine ⟨k*m⁻¹,?_⟩
    rw [show cr (N.ν 1) (leg (N.ν 0) (N.ν 1)) = m • cr (X.T.cuff 0) (X.T.cuff 1) from p',smul_smul,
      inv_mul_cancel_right₀ m₀]
    exact p
  obtain ⟨k,hk⟩ := par
  have k₀ : k ≠ 0 := by
    rintro rfl
    have := X.seamUnit 0
    rw [hk,zero_smul] at this; norm_num [lo] at this
  obtain ⟨N',hN⟩ := N.turned ⟨(P*D.axis (rank (r 0))^X.sense*P⁻¹)⁻¹,by
      rw [←flip_par (X.seamUnit 0) ms.1 hk]
      have h := X.rollP (Hex.flip (X.T.seam 0) (X.T.cuff 2))
      rw [flip_twice (X.seamUnit 0),flip_fix (sq 2 1 (by decide))] at h
      have b := J.mul (P*D.axis (rank (r 0))^X.sense*P⁻¹)⁻¹ (P*D.axis (rank (r 0))^X.sense*P⁻¹)
        (Hex.flip (X.T.seam 0) (X.T.cuff 2))
      rw [inv_mul_cancel,J.one] at b
      exact (b.trans (congrArg _ h)).symm⟩ (by
      have z : lo (X.T.seam 0) y.val = 0 := by rw [X.feet₀]; simp
      rw [hk,Hex.lo_smul] at z
      rw [lo_comm]; exact (mul_eq_zero.mp z).resolve_left k₀)
  exact N'.pant (by rw [hN]; exact neg_neg_iff_pos.mpr pos)

#print axioms Loop.pant
end
end Klein.Pants.Weave.Paving.Joint
