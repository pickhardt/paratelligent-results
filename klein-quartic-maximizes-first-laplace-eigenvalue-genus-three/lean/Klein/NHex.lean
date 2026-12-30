import MActual
import NFamily

/-! # The arc law from a hexagon in the covering plane
The hexagon is specified by the three cuff lifts that contain its
sides and by the feet of its seams. The classification of the embedded
arc is proved, and it uses no topology of the pair of pants. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

def isoOf (J : Frames a) (g : D.Γ) : Hex.Iso := ⟨(J.T g).L.toLinearMap,(J.T g).inner⟩

/-- One hexagon of a pair of pants, seen from its cuff p. Seam 0 joins
p to k, seam 1 joins p to the third cuff, seam 2 joins the last two. -/
structure Hexagon (J : Frames a) (c : Mark.L) (rank : ℕ → ℕ) (label : C.Point → Fin 4)
    (pant : Fin 4) (p k : ℕ) (P K : D.Γ) where
  third : ℕ
  mem : third ∈ c
  diff : third ≠ k
  Q : D.Γ
  T : Hex.Tile
  cuffUnit : ∀ i, Hex.lo (T.cuff i) (T.cuff i) = -1
  seamUnit : ∀ i, Hex.lo (T.seam i) (T.seam i) = -1
  square : ∀ i j, i.val+j.val ≠ 2 → Hex.lo (T.cuff i) (T.seam j) = 0
  opposite : ∀ i j, i.val+j.val = 2 → 0 < Hex.lo (T.cuff i) (T.seam j)
  side₀ : Hex.lo (T.seam 0) (T.seam 1) = cosh (l (rank p)/2)
  side₁ : Hex.lo (T.seam 0) (T.seam 2) = cosh (l (rank k)/2)
  side₂ : Hex.lo (T.seam 1) (T.seam 2) = cosh (l (rank third)/2)
  wall : ∀ (i : Fin 3) (v : Sky), Hex.lo (T.cuff i) v.val = 0 ↔
    ∃ s, v = move J (![P,K,Q] i) (line a (rank (![p,k,third] i)) s)
  sense : ℤ
  unit : Mark.Sign sense
  foot : ℝ
  feet₀ : ∀ s, Hex.lo (T.seam 0) (move J P (line a (rank p) s)).val = sinh (sense*(s-foot))
  feet₁ : ∀ s, Hex.lo (T.seam 1) (move J P (line a (rank p) s)).val =
    sinh (l (rank p)/2-sense*(s-foot))
  ahead : ∀ s, let v := (move J P (line a (rank p) s)).val
    0 < Hex.lo (T.cuff 1) v ∧ 0 < Hex.lo (T.cuff 2) v ∧ 0 < Hex.lo (T.seam 2) v
  rollP : ∀ v, (J.T (P*D.axis (rank p)^sense*P⁻¹)).L v = Hex.flip (T.seam 1) (Hex.flip (T.seam 0) v)
  turn : ℤ
  rollK : ∀ v, (J.T (K*D.axis (rank k)^turn*K⁻¹)).L v = Hex.flip (T.seam 2) (Hex.flip (T.seam 0) v)
  clear : ∀ v : Sky, T.In v.val ∨ (T.turn 0).In v.val → down a v ∈ away C rank c
  outside : ∀ s, ∀ᶠ v : Sky in 𝓝 (move J P (line a (rank p) s)),
    Hex.lo (T.cuff 0) v.val < 0 → label (down a v) ≠ pant

theorem slides_of_lifts (J : Frames a) {i j k : ℕ} {u v f : D.Γ} {r s b d : ℝ}
    (hb : move J (f*u) (line a j b) = line a i r) (hd : move J (f*v) (line a k d) = line a i s) :
    letI := quotient a
    Slides J i j k u v r s := by
  letI := quotient a
  have hc : Continuous (blend r s) := by unfold blend; fun_prop
  have back (h : D.Γ) (x y : Sky) (e : move J (f*h) x = y) : move J f⁻¹ y = move J h x := by
    rw [←e,move_mul,←move_mul J f⁻¹ f,inv_mul_cancel]
    exact Subtype.ext (J.one _)
  let γ : C(unitInterval,Sky) := ⟨fun z => move J f⁻¹ (line a i (blend r s z)),
    (move_cont J _).comp ((line_cont J i).comp hc)⟩
  refine ⟨γ,.const _ b,.const _ d,
    ⟨fun z => down a (γ z.2),(deck_cover J).continuous.comp (γ.continuous.comp continuous_snd)⟩,
    ?_,?_,fun _ => rfl,?_,?_,?_⟩
  · change move J f⁻¹ (line a i (blend r s 0)) = _
    rw [blend_zero]; exact back _ _ _ hb
  · change move J f⁻¹ (line a i (blend r s 1)) = _
    rw [blend_one]; exact back _ _ _ hd
  · intro z
    change down a (move J f⁻¹ (line a i (blend r s 0))) = _
    rw [blend_zero,back _ _ _ hb,down_move,down_line]; rfl
  · intro z
    change down a (move J f⁻¹ (line a i (blend r s 1))) = _
    rw [blend_one,back _ _ _ hd,down_move,down_line]; rfl
  · intro z
    change down a (move J f⁻¹ _) = _
    rw [down_move,down_line]

theorem axis_shift (J : Frames a) (i : ℕ) (n : ℤ) (s : ℝ) :
    move J (D.axis i ^ n) (line a i s) = line a i (s+n*l i) := by
  have h := move_period J i n (s+n*l i)
  rwa [add_sub_cancel_right] at h

theorem conj_shift (J : Frames a) (P : D.Γ) (i : ℕ) (n : ℤ) (s : ℝ) :
    move J (P*D.axis i^n*P⁻¹) (move J P (line a i s)) = move J P (line a i (s+n*l i)) := by
  rw [←move_mul,inv_mul_cancel_right,move_mul,axis_shift]

/-- A translated and directed geodesic is a unit speed track. -/
theorem track (J : Frames a) (h : D.Γ) (i : ℕ) (r : ℝ) {e : ℤ} (sg : Mark.Sign e) :
    ∃ x w, Hex.Track x w ∧ ∀ u, Hex.go x w u = (move J h (line a i (r+e*u))).val := by
  let τ := C.tangent i 0
  let F := J.F (C.path i 0)
  let v : Space := (sinh r,cosh r*τ.1,cosh r*τ.2)
  have un : τ.1*τ.1+τ.2*τ.2 = 1 := C.speed i 0
  have cs := cosh_sq_sub_sinh_sq r
  have e2 : (e:ℝ)*e = 1 := by rcases sg with rfl|rfl <;> norm_num
  let L : Space →ₗ[ℝ] Space := (J.T h).L.toLinearMap.comp F.L.toLinearMap
  have iso (p q : Space) : lor (L p) (L q) = lor p q :=
    ((J.T h).inner _ _).trans (F.inner p q)
  refine ⟨L (ray r τ),(e:ℝ)•L v,⟨?_,?_,?_⟩,fun u => ?_⟩
  · change lor (L _) (L _) = 1
    rw [iso]; exact (Lifted.valid (C.speed i 0) r).1
  · rw [←map_smul]
    change lor (L _) (L _) = -1
    rw [iso]
    simp only [lor,Lifted.dot,v,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (sinh r^2-cosh r^2*(τ.1*τ.1+τ.2*τ.2))*e2 - cosh r^2*un - cs
  · rw [←map_smul]
    change lor (L _) (L _) = 0
    rw [iso]
    simp only [lor,Lifted.dot,ray,v,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination -e*sinh r*cosh r*un
  · have lin : Hex.go (L (ray r τ)) ((e:ℝ)•L v) u = L (cosh u•ray r τ+sinh u•((e:ℝ)•v)) := by
      rw [map_add,map_smul,map_smul,map_smul]
      rfl
    rw [lin]
    change L _ = (J.T h).L (a.frame (C.path i 0) (ray (r+e*u) τ))
    rw [←J.frame]
    change L _ = L _
    congr 1
    rcases sg with rfl|rfl
    · simp only [Int.cast_one,one_mul,one_smul,ray,v,cosh_add,sinh_add]
      ext <;> simp <;> ring
    · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_smul,one_smul,ray,v,
        cosh_add,sinh_add,cosh_neg,sinh_neg]
      ext <;> simp <;> ring

theorem lap (L u : ℝ) (pos : 0 < L) : ∃ m : ℤ, -(L/2) ≤ u-m*L ∧ u-m*L ≤ L/2 := by
  refine ⟨⌊u/L+1/2⌋,?_⟩
  have a := Int.floor_le (u/L+1/2)
  have b := Int.lt_floor_add_one (u/L+1/2)
  have e : u/L*L = u := div_mul_cancel₀ _ pos.ne'
  constructor <;> nlinarith only [a,b,e,pos]

namespace Hexagon
variable {J : Frames a} {label : C.Point → Fin 4} {pant : Fin 4} {p k t : ℕ} {P K : D.Γ}
  (H : Hexagon J c rank label pant p k P K)

include H in
theorem ok (sys : ∀ i, 3.92932 < l i) (hp : l (rank p) < 4.19) (hk : l (rank k) < 4.19)
    (h₃ : l (rank H.third) < 4.19) : H.T.Ok := by
  have b (i) (h : l i < 4.19) := Hex.half_bounds (sys i) h
  have c₀ := b _ hp
  have c₁ := b _ hk
  have c₂ := b _ h₃
  rw [←H.side₀] at c₀
  rw [←H.side₁] at c₁
  rw [←H.side₂] at c₂
  refine ⟨H.cuffUnit,H.seamUnit,H.square,?_,?_⟩
  · intro i j e
    have pos := H.opposite i j e
    have u := H.cuffUnit i
    have s := fun j => H.square i j
    fin_cases i <;> fin_cases j <;> try (exact absurd e (by decide))
    · exact Hex.altitude (H.seamUnit 0) (H.seamUnit 1) (H.seamUnit 2) u
        (s 0 (by decide)) (s 1 (by decide)) pos c₀.1 c₀.2 c₁.1 c₂.1
    · exact Hex.altitude (H.seamUnit 0) (H.seamUnit 2) (H.seamUnit 1) u
        (s 0 (by decide)) (s 2 (by decide)) pos c₁.1 c₁.2 c₀.1 (by rw [Hex.lo_comm]; exact c₂.1)
    · exact Hex.altitude (H.seamUnit 1) (H.seamUnit 2) (H.seamUnit 0) u
        (s 1 (by decide)) (s 2 (by decide)) pos c₂.1 c₂.2
        (by rw [Hex.lo_comm]; exact c₀.1) (by rw [Hex.lo_comm]; exact c₁.1)
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ne
      | exact c₀.1
      | exact c₁.1
      | exact c₂.1
      | (rw [Hex.lo_comm]; exact c₀.1)
      | (rw [Hex.lo_comm]; exact c₁.1)
      | (rw [Hex.lo_comm]; exact c₂.1)

theorem rolls : Hex.Rolls (isoOf J) H.T (P*D.axis (rank p)^H.sense*P⁻¹)
    (K*D.axis (rank k)^H.turn*K⁻¹) :=
  ⟨J.one,J.mul,H.rollP,H.rollK⟩

include H in
/-- The far seam of the neighbouring hexagon does not meet cuff p. -/
theorem distant (ok : H.T.Ok) (s : ℝ) :
    0 < Hex.lo ((H.T.turn 0).seam 2) (move J P (line a (rank p) s)).val := by
  let φ : ℝ → ℝ := fun y => Hex.lo ((H.T.turn 0).seam 2) (move J P (line a (rank p) y)).val
  have cφ : Continuous φ := by
    have h : Continuous (fun y => (move J P (line a (rank p) y)).val) :=
      continuous_subtype_val.comp ((move_cont J P).comp (line_cont J _))
    simp only [φ,Hex.lo]
    fun_prop
  have base : 0 < φ H.foot := by
    change 0 < Hex.lo (Hex.flip (H.T.seam 0) (H.T.seam 2)) _
    rw [Hex.lo_flip,H.feet₀,sub_self,mul_zero,sinh_zero,mul_zero,add_zero]
    exact (H.ahead _).2.2
  by_contra neg
  obtain ⟨y,hy⟩ := mem_range_of_exists_le_of_exists_ge cφ ⟨s,not_lt.mp neg⟩ ⟨_,base.le⟩
  have q := Hex.separated (move J P (line a (rank p) y)).property.1
    (move J P (line a (rank p) y)).property.1 (H.cuffUnit 0) ((ok.turn 0).seam 2)
    (by rw [Hex.lo_comm]; exact (H.wall 0 _).mpr ⟨y,rfl⟩) (by rw [Hex.lo_comm]; exact hy)
  have u : Hex.lo (move J P (line a (rank p) y)).val (move J P (line a (rank p) y)).val = 1 :=
    (move J P (line a (rank p) y)).property.1
  have v : Hex.lo (H.T.cuff 0) ((H.T.turn 0).seam 2) = Hex.lo (H.T.cuff 0) (H.T.seam 2) := by
    change Hex.lo _ (Hex.flip (H.T.seam 0) (H.T.seam 2)) = _
    rw [Hex.lo_comm,Hex.lo_flip,Hex.lo_comm (H.T.seam 0),H.square 0 0 (by decide),
      Hex.lo_comm]
    ring
  rw [u,v] at q
  have := ok.high 0 2 rfl
  nlinarith only [q,this]

theorem back_val (J : Frames a) (h : D.Γ) (v : Sky) :
    (isoOf J h).L (move J h⁻¹ v).val = v.val := by
  change (move J h (move J h⁻¹ v)).val = _
  rw [←move_mul,mul_inv_cancel]
  exact J.one _

include H in
/-- The embedded arc runs beside the prescribed seam. -/
theorem slides (sys : ∀ i, 3.92932 < l i) (short : ∀ i ∈ c, l (rank i) < 4.19)
    (st : l (rank t) < 4.19) (hp : p ∈ c) (hk : k ∈ c)
    (apart : ∀ i ∈ c, ∀ j ∈ c, ∀ r s, C.path (rank i) r = C.path (rank j) s → i = j)
    {e : ℤ} (sg : Mark.Sign e) {r s : ℝ} (A : Portion C rank c t e p k r s)
    (inside : ∀ z ∈ interval e r s, label (C.path (rank t) z) = pant) :
    letI := quotient a
    Slides J (rank t) (rank p) (rank k) P K r s := by
  have ok := H.ok sys (short p hp) (short k hk) (short _ H.mem)
  have rl := H.rolls
  have e2 : (e:ℝ)*e = 1 := by rcases sg with rfl|rfl <;> norm_num
  have n2 : (H.sense:ℝ)*H.sense = 1 := by rcases H.unit with h|h <;> rw [h] <;> norm_num
  obtain ⟨s₀,hs₀⟩ := A.start
  obtain ⟨d₀,hd₀⟩ := A.finish
  obtain ⟨f,hf⟩ := orbit J (u := line a (rank p) s₀) (v := line a (rank t) r)
    (by rw [down_line,down_line,hs₀])
  obtain ⟨m,m₀,m₁⟩ := lap (l (rank p)) (H.sense*(s₀-H.foot)) (C.positiveLength _)
  let n : ℤ := -(m*H.sense)
  let s₁ := s₀+n*l (rank p)
  let h := P*D.axis (rank p)^n*f⁻¹
  have start : move J h (line a (rank t) r) = move J P (line a (rank p) s₁) := by
    rw [←hf,←move_mul,inv_mul_cancel_right,move_mul,axis_shift]
  have pos₁ : (H.sense:ℝ)*(s₁-H.foot) = H.sense*(s₀-H.foot)-m*l (rank p) := by
    simp only [s₁,n]; push_cast
    linear_combination -(m:ℝ)*l (rank p)*n2
  rw [←pos₁] at m₀ m₁
  obtain ⟨x,w,tr,go⟩ := track J h (rank t) r sg
  let E := (e:ℝ)*(s-r)
  have Epos : 0 < E := A.extent.1
  have atE : r+e*E = s := by simp only [E]; linear_combination (s-r)*e2
  have shortE : cosh E < 34 := by
    refine lt_of_le_of_lt ?_ (Hex.whole (C.positiveLength (rank t)) st)
    rw [cosh_le_cosh,abs_of_pos Epos,abs_of_pos (C.positiveLength _)]
    exact A.extent.2.le
  have go₀ : Hex.go x w 0 = (move J P (line a (rank p) s₁)).val := by
    rw [go,mul_zero,add_zero,start]
  have mid (u : ℝ) (h₀ : 0 < u) (h₁ : u < E) : r+e*u ∈ interval e r s := by
    have y : (e:ℝ)*(r+e*u) = e*r+u := by linear_combination u*e2
    have z : (e:ℝ)*s = e*r+E := by simp only [E]; ring
    constructor
    · change (e:ℝ)*r < e*(r+e*u); linarith only [y,h₀]
    · change (e:ℝ)*(r+e*u) < e*s; linarith only [y,z,h₁]
  have names : ∀ i : Fin 3, ![p,k,H.third] i ∈ c := by
    intro i; fin_cases i <;> first | exact hp | exact hk | exact H.mem
  have hit (U : Hex.Tile) (hU : Hex.Orbit (isoOf J) H.T ⊤ U) (i : Fin 3) (u : ℝ)
      (z : Hex.lo (U.cuff i) (Hex.go x w u) = 0) :
      ∃ y, C.path (rank t) (r+e*u) = C.path (rank (![p,k,H.third] i)) y := by
    obtain ⟨b,hb⟩ := hU.cuffs rl ok i
    rw [hb,go,←back_val J b,(isoOf J b).inner] at z
    obtain ⟨y,hy⟩ := (H.wall i _).mp z
    refine ⟨y,?_⟩
    have := congrArg (down a) hy
    rwa [down_move,down_move,down_move,down_line,down_line] at this
  have clear (U : Hex.Tile) (hU : Hex.Orbit (isoOf J) H.T ⊤ U) (u : ℝ)
      (z : U.In (Hex.go x w u)) : C.path (rank t) (r+e*u) ∈ away C rank c := by
    rw [go] at z
    obtain ⟨b,_,hb⟩ := hU
    have := H.clear (move J b⁻¹ (move J h (line a (rank t) (r+e*u)))) (by
      rcases hb with rfl|rfl
      · left; rwa [←back_val J b,Hex.in_move] at z
      · right; rwa [←back_val J b,Hex.in_move] at z)
    rwa [down_move,down_move,down_line] at this
  have W : Hex.World x w E (Hex.Orbit (isoOf J) H.T ⊤) := by
    refine ⟨?_,fun U hU i => hU.turn rl ok i (Subgroup.mem_top _),?_,?_,?_⟩
    · rintro U ⟨b,_,rfl|rfl⟩
      · exact ok.move _
      · exact (ok.turn 0).move _
    · intro U hU u h₀ h₁ i z
      obtain ⟨y,hy⟩ := hit U hU i u z
      have q := mid u h₀ h₁
      exact A.inside _ q.1 q.2 _ (names i) y hy
    · intro U hU z
      have q := clear U hU E z
      rw [atE] at q
      exact q k hk d₀ hd₀
    · intro U hU i ne z
      obtain ⟨y,hy⟩ := hit U hU i E z
      rw [atE,hd₀] at hy
      have q := apart k hk _ (names i) _ _ hy
      fin_cases i
      · exact A.different q.symm
      · exact ne rfl
      · exact H.diff q.symm
  let Z := Subgroup.zpowers (P*D.axis (rank p)^H.sense*P⁻¹)
  have wide (U : Hex.Tile) (hU : Hex.Orbit (isoOf J) H.T Z U) :
      Hex.Orbit (isoOf J) H.T ⊤ U := by
    obtain ⟨b,_,hb⟩ := hU
    exact ⟨b,Subgroup.mem_top _,hb⟩
  have up (U : Hex.Tile) (hU : Hex.Orbit (isoOf J) H.T Z U) (h₀ : U.cuff 0 = H.T.cuff 0) :
      ∀ᶠ u in 𝓝[>] 0, 0 < Hex.lo (U.cuff 0) (Hex.go x w u) := by
    have path : Continuous (fun u : ℝ => move J h (line a (rank t) (r+e*u))) :=
      (move_cont J h).comp ((line_cont J _).comp (by fun_prop))
    have lim : Tendsto (fun u : ℝ => move J h (line a (rank t) (r+e*u))) (𝓝[>] 0)
        (𝓝 (move J P (line a (rank p) s₁))) := by
      have := path.tendsto 0
      simp only [mul_zero,add_zero,start] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [lim.eventually (H.outside s₁),Ioo_mem_nhdsGT Epos] with u far hu
    have nz := W.free U (wide U hU) u hu.1 hu.2 0
    refine lt_of_le_of_ne (le_of_not_lt fun neg => ?_) nz.symm
    rw [h₀,go] at neg
    apply far neg
    rw [down_move,down_line]
    exact inside _ (mid u hu.1 hu.2)
  obtain ⟨T₁,o₁,c₀,s₀',cs⟩ : ∃ U, Hex.Orbit (isoOf J) H.T Z U ∧ U.cuff 0 = H.T.cuff 0 ∧
      (∀ i, 0 ≤ Hex.lo (U.seam i) (Hex.go x w 0)) ∧
      0 < Hex.lo (U.cuff 1) (Hex.go x w 0) ∧ 0 < Hex.lo (U.cuff 2) (Hex.go x w 0) ∧
        0 < Hex.lo (U.seam 2) (Hex.go x w 0) := by
    have f₀ := H.feet₀ s₁
    have f₁ := H.feet₁ s₁
    obtain ⟨a₁,a₂,a₃⟩ := H.ahead s₁
    rw [←go₀] at f₀ f₁ a₁ a₂ a₃
    by_cases side : 0 ≤ (H.sense:ℝ)*(s₁-H.foot)
    · refine ⟨H.T,⟨1,Z.one_mem,Or.inl (rl.unmoved _).symm⟩,rfl,fun i => ?_,a₁,a₂,a₃⟩
      fin_cases i
      · change 0 ≤ Hex.lo (H.T.seam 0) _
        rw [f₀]; exact sinh_nonneg_iff.mpr side
      · change 0 ≤ Hex.lo (H.T.seam 1) _
        rw [f₁]; exact sinh_nonneg_iff.mpr (sub_nonneg.mpr m₁)
      · exact a₃.le
    · push_neg at side
      -- the point lies on the second hexagon, one lap back along seam 1
      have g₁ : Hex.lo ((H.T.turn 0).seam 1) (Hex.go x w 0) =
          sinh (l (rank p)/2+H.sense*(s₁-H.foot)) := by
        change Hex.lo (Hex.flip (H.T.seam 0) (H.T.seam 1)) _ = _
        rw [Hex.lo_flip,Hex.lo_comm (H.T.seam 1) (H.T.seam 0),H.side₀,f₀,f₁,sinh_sub,sinh_add]
        ring
      have at₂ := H.ahead (s₁+(H.sense:ℝ)*l (rank p))
      have roll (n₀ : Space) : Hex.lo (Hex.flip (H.T.seam 0) (Hex.flip (H.T.seam 1) n₀))
          (Hex.go x w 0) = Hex.lo n₀ (move J P (line a (rank p) (s₁+(H.sense:ℝ)*l (rank p)))).val := by
        rw [go₀,←conj_shift J P (rank p) H.sense s₁]
        have q := (isoOf J (P*D.axis (rank p)^H.sense*P⁻¹)).inner
          (Hex.flip (H.T.seam 0) (Hex.flip (H.T.seam 1) n₀)) (move J P (line a (rank p) s₁)).val
        rw [←q]
        change Hex.lo ((J.T _).L _) _ = _
        rw [H.rollP,Hex.flip_twice (H.seamUnit 0),Hex.flip_twice (H.seamUnit 1)]
        rfl
      have far : 0 < Hex.lo ((H.T.turn 0).seam 2) (Hex.go x w 0) := by
        rw [go₀]; exact H.distant ok s₁
      refine ⟨H.T.turn 0,⟨1,Z.one_mem,Or.inr (rl.unmoved _).symm⟩,
        Hex.flip_fix (H.square 0 0 (by decide)),?_,?_,?_,?_⟩
      · intro i
        fin_cases i
        · change 0 ≤ Hex.lo (Hex.flip (H.T.seam 0) (H.T.seam 0)) _
          rw [Hex.flip_self (H.seamUnit 0),f₀]
          exact (neg_pos.mpr (sinh_neg_iff.mpr side)).le
        · change 0 ≤ Hex.lo ((H.T.turn 0).seam 1) _
          rw [g₁]; exact sinh_nonneg_iff.mpr (by linarith only [m₀])
        · exact far.le
      · change 0 < Hex.lo (Hex.flip (H.T.seam 0) (H.T.cuff 1)) _
        rw [Hex.flip_fix (H.square 1 0 (by decide))]; exact a₁
      · have q := roll (H.T.cuff 2)
        rw [Hex.flip_fix (H.square 2 1 (by decide))] at q
        change 0 < Hex.lo (Hex.flip (H.T.seam 0) (H.T.cuff 2)) _
        rw [q]; exact at₂.2.1
      · exact far
  have ok₁ := W.ok _ (wide _ o₁)
  obtain ⟨V,nV,en⟩ := Hex.begins ok₁ cs.1 cs.2.1 cs.2.2 s₀' tr (up _ o₁ c₀)
  have oV := nV.orbit rl ok o₁
  have on : Hex.lo (V.cuff 0) (Hex.go x w 0) = 0 := by
    rw [nV.first W (wide _ o₁),c₀,go₀]
    exact (H.wall 0 _).mpr ⟨s₁,rfl⟩
  obtain ⟨V',nV',z⟩ := W.arrive tr (wide _ oV) Epos shortE on en
  obtain ⟨b,⟨j,hj⟩,hb⟩ := (nV'.orbit rl ok oV).second ok
  rw [hb,go,atE,←back_val J b,(isoOf J b).inner] at z
  obtain ⟨y,hy⟩ := (H.wall 1 _).mp z
  have hj : b = P*D.axis (rank p)^(H.sense*j)*P⁻¹ := by
    rw [←hj]
    change (P*D.axis (rank p)^H.sense*P⁻¹)^j = _
    rw [conj_zpow,zpow_mul]
  have undo (u v : Sky) (g : D.Γ) (q : move J g⁻¹ u = v) : move J g v = u := by
    rw [←q,←move_mul,mul_inv_cancel]; exact Subtype.ext (J.one _)
  refine slides_of_lifts J (f := h⁻¹*b) (b := s₁-((H.sense*j:ℤ):ℝ)*l (rank p)) (d := y) ?_ ?_
  · rw [mul_assoc,move_mul,move_mul,hj,conj_shift,sub_add_cancel,←start,←move_mul,
      inv_mul_cancel]
    exact Subtype.ext (J.one _)
  · rw [mul_assoc,move_mul,move_mul]
    have q : move J b (move J K (line a (rank k) y)) = move J h (line a (rank t) s) :=
      undo _ _ _ hy
    rw [q,←move_mul,inv_mul_cancel]
    exact Subtype.ext (J.one _)

#print axioms slides
end Hexagon
end Joint
end
end Klein.Pants.Weave.Paving
