import NGlide

/-! # The 21 shortest geodesics and their symmetries
The curves are the translates of the axis of the glide by 21 rotations. The 336
symmetries permute them, by a shift or a reversal of the parameter, and carry
the crossing matrix to plus or minus itself. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Projective Klein.Stability.Symmetry.Canonical
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

def curveWord (i : Fin 21) : List (Fin 3) := ([[], [1, 0], [0, 1], [1, 0, 1, 0], [1, 0, 1, 0, 1, 0], [0, 1, 0, 1], [2, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1], [1, 0, 2, 1, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0], [2, 0, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 1, 0, 1, 0, 1], [1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [0, 2, 1, 0, 1, 0, 1, 0], [0, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 2, 0, 1, 0, 1, 0, 1], [0, 1, 0, 2, 1, 0, 1, 0, 1, 0], [2, 0, 1, 0, 2, 1, 0, 1, 0, 1], [2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 0]] : List (List (Fin 3))).getD i []
def wallCurve (w : Fin 3) (i : Fin 21) : Fin 21 := (([[0, 2, 1, 5, 7, 3, 13, 4, 18, 9, 14, 15, 17, 6, 10, 11, 19, 12, 8, 16, 20], [1, 0, 3, 2, 5, 4, 9, 7, 13, 6, 10, 18, 14, 8, 12, 15, 17, 16, 11, 20, 19], [1, 0, 2, 3, 6, 9, 4, 10, 12, 5, 7, 20, 8, 14, 13, 15, 17, 16, 19, 18, 11]] : List (List (Fin 21))).getD w []).getD i 0
def wallShift (w : Fin 3) (i : Fin 21) : ℕ := (([[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 3, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [1, 7, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 3, 0, 0, 0]] : List (List ℕ)).getD w []).getD i 0
def wallFlip (w : Fin 3) (i : Fin 21) : Bool := (([[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true]] : List (List Bool)).getD w []).getD i false

/-- The group element of a word in the walls. -/
def wordItem : List (Fin 3) → Column.G
  | [] => ⟨1,0,0,1⟩
  | w::l => (Column.side w).times (wordItem l)

/-- The word of a stabilizer element of the axis. -/
def axisWord (n : ℕ) (b : Bool) : List (Fin 3) := (List.replicate n [0,1,2]).flatten ++ (if b then [0] else [])

theorem wall_table : ∀ (w : Fin 3) (i : Fin 21),
    wordItem (w::curveWord i) = wordItem (curveWord (wallCurve w i) ++ axisWord (wallShift w i) (wallFlip w i)) := by
  decide +kernel

theorem wall_involution : ∀ (w : Fin 3) (i : Fin 21), wallCurve w (wallCurve w i) = i := by decide +kernel

theorem wall_cosine : ∀ (w : Fin 3) (i j : Fin 21),
    Darts.cosineEntry (wallCurve w i) (wallCurve w j) = -Darts.cosineEntry i j := by decide +kernel

theorem curve_even : ∀ i, (curveWord i).length % 2 = 0 := by decide +kernel

def wallIndex (w : Fin 3) : Symmetry.G := (labelled_element (Atlas.wall w)).choose
theorem wallIndex_item (w : Fin 3) : item (wallIndex w) = Column.side w := (labelled_element (Atlas.wall w)).choose_spec

variable (u : UpperUniformization)

def wordMotion : List (Fin 3) → KleinCurve → KleinCurve
  | [], p => p
  | w::l, p => motion u.data.edge (wallIndex w) (wordMotion l p)

theorem wordMotion_append (l m : List (Fin 3)) (p : KleinCurve) :
    wordMotion u (l++m) p = wordMotion u l (wordMotion u m p) := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append,wordMotion,ih]

theorem item_zero : item 0 = ⟨1,0,0,1⟩ := by rw [enumeration]; decide +kernel

/-- Words with the same element act alike. -/
theorem wordMotion_eq (l : List (Fin 3)) : ∃ k : Symmetry.G, item k = wordItem l ∧
    ∀ p, wordMotion u l p = motion u.data.edge k p := by
  induction l with
  | nil => exact ⟨0,item_zero,fun p => (motion_one u.data.edge p).symm⟩
  | cons w l ih =>
    obtain ⟨k,h,e⟩ := ih
    obtain ⟨j,hj⟩ := labelled_element (times_mem _ _ (named (wallIndex w)) (named k))
    refine ⟨j,by rw [hj,wallIndex_item,h]; rfl,fun p => ?_⟩
    rw [motion_mul u.data.edge (wallIndex w) k j hj.symm,←e]; rfl

theorem wordMotion_congr {l m : List (Fin 3)} (h : wordItem l = wordItem m) (p : KleinCurve) :
    wordMotion u l p = wordMotion u m p := by
  obtain ⟨j,hj,ej⟩ := wordMotion_eq u l
  obtain ⟨k,hk,ek⟩ := wordMotion_eq u m
  have : j = k := item_inj (by rw [hj,hk,h])
  rw [ej,ek,this]

/-- The walls in the half-plane. -/
def wallMatrix (w : Fin 3) : SL(2,ℝ) := if w = 0 then wall0 else if w = 1 then 1 else half

theorem neg_or {g h : SL(2,ℝ)} (e : g = h ∨ g = -h) (z : ℍ) : g • z = h • z := by
  rcases e with rfl|rfl
  · rfl
  · exact neg_act h z

theorem wall_matrix (w : Fin 3) : plane (seen (DeckFrame.wall w)) = wallMatrix w ∨
    plane (seen (DeckFrame.wall w)) = -wallMatrix w := by
  have e (v : Fin 3) : (seen (DeckFrame.wall v)).pos = false := by rw [seen_pos]; fin_cases v <;> rfl
  have h : plane (seen (DeckFrame.wall w)) = ⟨realMatrix (seen (DeckFrame.wall w)).q,
      (realMatrix_det _).trans (seen (DeckFrame.wall w)).unit⟩*half := by rw [plane,e]; rfl
  rw [h]
  fin_cases w
  · left
    apply ext4 <;> simp [realMatrix_entries,seen,DeckFrame.wall,DeckFrame.w0,DeckFrame.w1,DeckFrame.mul,DeckFrame.twist,
      Hurwitz.mul,Hurwitz.flip,Hurwitz.i0,Hurwitz.j0,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis,wallMatrix,
      half,wall0,Matrix.mul_apply,Fin.sum_univ_two,tau,rad] <;> ring
  · left
    apply ext4 <;> simp [realMatrix_entries,seen,DeckFrame.wall,DeckFrame.w1,DeckFrame.mul,DeckFrame.twist,
      Hurwitz.mul,Hurwitz.flip,Hurwitz.i0,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis,wallMatrix,
      half,Matrix.mul_apply,Fin.sum_univ_two]
  · right
    apply ext4 <;> simp [realMatrix_entries,seen,DeckFrame.wall,DeckFrame.w2,DeckFrame.w1,DeckFrame.mul,DeckFrame.twist,
      Hurwitz.mul,Hurwitz.flip,Hurwitz.i0,Hurwitz.e0,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis,wallMatrix,
      half,Matrix.mul_apply,Fin.sum_univ_two]

theorem wall_plane (w : Fin 3) (z : ℍ) : plane (seen (DeckFrame.wall w)) • z = wallMatrix w • z :=
  neg_or (wall_matrix w) z

theorem wallMotion (w : Fin 3) (z : ℍ) :
    motion u.data.edge (wallIndex w) (u.p z) = u.p (wallMatrix w • mirror z : ℍ) := by
  rw [motion_half u (DeckFrame.wall_named w _ (wallIndex_item w)),wall_plane]
  have : (DeckFrame.wall w).pos = false := by fin_cases w <;> rfl
  rw [this]; rfl

def wordMatrix : List (Fin 3) → SL(2,ℝ)
  | [] => 1
  | w::l => wallMatrix w*tilt (wordMatrix l)

theorem mirror_word (l : List (Fin 3)) (z : ℍ) :
    wordMotion u l (u.p z) = u.p (wordMatrix l • flipBy (l.length % 2 == 0) z : ℍ) := by
  induction l with
  | nil => simp [wordMotion,wordMatrix,flipBy]
  | cons w l ih =>
    rw [wordMotion,ih,wallMotion,wordMatrix,mul_smul,mirror_smul]
    congr 4
    rcases Nat.mod_two_eq_zero_or_one l.length with h|h
    · have k : (l.length+1)%2 = 1 := by omega
      simp [flipBy,h,k]
    · have k : (l.length+1)%2 = 0 := by omega
      simp [flipBy,h,k,mirror_mirror]

section Axis
variable {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

def axisFrame : SL(2,ℝ) := (glide_axis ref).choose

/-- The base curve. -/
def baseCurve (s : ℝ) : KleinCurve := u.p (axisFrame ref • point s 0 : ℍ)

theorem glide_curve (s : ℝ) : wordMotion u [0,1,2] (baseCurve u ref s) = baseCurve u ref (s+L/8) := by
  have h : glide*tilt (axisFrame ref) = axisFrame ref*vertical (L/8) ∨
      glide*tilt (axisFrame ref) = -(axisFrame ref*vertical (L/8)) := (glide_axis ref).choose_spec.1
  have m : wordMatrix [0,1,2] = glide := by
    rw [glide_wall]
    apply ext4 <;> simp [wordMatrix,wallMatrix,tilt,half,wall0,Matrix.mul_apply,Fin.sum_univ_two]
  rw [baseCurve,mirror_word,m]
  change u.p (glide • mirror (axisFrame ref • point s 0) : ℍ) = _
  rw [mirror_smul,mirror_point,neg_zero,←mul_smul,neg_or h,mul_smul,vertical_point,add_comm]
  rfl

theorem wall_curve (s : ℝ) : wordMotion u [0] (baseCurve u ref s) = baseCurve u ref (-s) := by
  have h : wall0*tilt (axisFrame ref) = axisFrame ref*half ∨
      wall0*tilt (axisFrame ref) = -(axisFrame ref*half) := (glide_axis ref).choose_spec.2.1
  have m : wordMatrix [0] = wall0 := by simp [wordMatrix,wallMatrix]
  rw [baseCurve,mirror_word,m]
  change u.p (wall0 • mirror (axisFrame ref • point s 0) : ℍ) = _
  rw [mirror_smul,mirror_point,neg_zero,←mul_smul,neg_or h,mul_smul,half_point]
  rfl

theorem axis_curve (n : ℕ) (b : Bool) (s : ℝ) : wordMotion u (axisWord n b) (baseCurve u ref s) =
    baseCurve u ref ((if b then -1 else 1)*s+n*(L/8)) := by
  rw [axisWord,wordMotion_append]
  have e : wordMotion u (if b then [0] else []) (baseCurve u ref s) = baseCurve u ref ((if b then -1 else 1)*s) := by
    cases b
    · simp [wordMotion]
    · simpa using wall_curve u ref s
  rw [e]
  generalize (if b then -1 else 1)*s = t
  induction n with
  | zero => simp [wordMotion]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,wordMotion_append,ih,glide_curve]
    congr 1; push_cast; ring

/-- The frame of the i-th curve. -/
def curveFrame (i : Fin 21) : SL(2,ℝ) := wordMatrix (curveWord i)*axisFrame ref

def curve (i : Fin 21) (s : ℝ) : KleinCurve := cover u (curveFrame ref i) (point s 0)

theorem curve_word (i : Fin 21) (s : ℝ) : curve u ref i s = wordMotion u (curveWord i) (baseCurve u ref s) := by
  rw [baseCurve,mirror_word,curve_even i]
  change u.p ((wordMatrix (curveWord i)*axisFrame ref) • point s 0 : ℍ) = _
  rw [mul_smul]; rfl

/-- A wall permutes the 21 curves. -/
theorem wall_motion (w : Fin 3) (i : Fin 21) (s : ℝ) : motion u.data.edge (wallIndex w) (curve u ref i s) =
    curve u ref (wallCurve w i) ((if wallFlip w i then -1 else 1)*s+wallShift w i*(L/8)) := by
  rw [curve_word,curve_word]
  change wordMotion u (w::curveWord i) _ = _
  rw [wordMotion_congr u (wall_table w i),wordMotion_append,axis_curve]

/-- Every symmetry permutes the 21 curves. The crossing matrix is even for
rotations and odd for reflections. -/
theorem symmetry_curves (g : Symmetry.G) : ∃ (ϖ : Equiv.Perm (Fin 21)) (σ c : Fin 21 → ℝ),
    (∀ i, σ i = 1 ∨ σ i = -1) ∧
    (∀ i s, motion u.data.edge g (curve u ref i s) = curve u ref (ϖ i) (σ i*s+c i)) ∧
    ∀ i j, Darts.cosineEntry (ϖ i) (ϖ j) = (if (item g).sign then 1 else -1)*Darts.cosineEntry i j := by
  refine Atlas.path (fun g => ∃ (ϖ : Equiv.Perm (Fin 21)) (σ c : Fin 21 → ℝ),
    (∀ i, σ i = 1 ∨ σ i = -1) ∧
    (∀ i s, motion u.data.edge g (curve u ref i s) = curve u ref (ϖ i) (σ i*s+c i)) ∧
    ∀ i j, Darts.cosineEntry (ϖ i) (ϖ j) = (if (item g).sign then 1 else -1)*Darts.cosineEntry i j) ?_ ?_ g
  · refine ⟨1,fun _ => 1,fun _ => 0,fun _ => .inl rfl,fun i s => by rw [motion_one]; simp,fun i j => ?_⟩
    rw [item_zero]; simp [show (Column.G.sign ⟨1,0,0,1⟩) = true by decide]
  · rintro w j ⟨ϖ,σ,c,hσ,hm,hc⟩
    have e : (item (wallIndex w)).times (item j) = item (Atlas.reflect true w j) := by
      rw [wallIndex_item,enumeration,enumeration,Atlas.crossing]; rfl
    let ρ : Equiv.Perm (Fin 21) := ⟨wallCurve w,wallCurve w,wall_involution w,wall_involution w⟩
    refine ⟨ϖ.trans ρ,fun i => (if wallFlip w (ϖ i) then -1 else 1)*σ i,
      fun i => (if wallFlip w (ϖ i) then -1 else 1)*c i+wallShift w (ϖ i)*(L/8),fun i => ?_,fun i s => ?_,fun i j' => ?_⟩
    · beta_reduce
      rcases hσ i with h|h <;> rw [h] <;> split <;> norm_num
    · rw [motion_mul u.data.edge _ _ _ e,hm,wall_motion]
      change curve u ref (wallCurve w (ϖ i)) _ = curve u ref (wallCurve w (ϖ i)) _
      congr 1; ring
    · change Darts.cosineEntry (wallCurve w (ϖ i)) (wallCurve w (ϖ j')) = _
      rw [wall_cosine,hc]
      have s : (item (Atlas.reflect true w j)).sign = !(item j).sign := by
        rw [←e,times_sign,wallIndex_item]
        have : ∀ w : Fin 3, (Column.side w).sign = false := by decide
        rw [this]; cases (item j).sign <;> simp
      rw [s]; cases (item j).sign <;> simp

end Axis
/-- Exchange of the two coordinates. -/
def swap (r : SplitMatrix) : SplitMatrix := !![r 1 1,r 1 0;r 0 1,r 0 0]

theorem swap_real (q : Hurwitz) : swap (realMatrix q) = realMatrix q.flip := by
  rw [realMatrix_entries,realMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,Hurwitz.flip,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis] <;> ring

theorem order_swap {r : SplitMatrix} (h : r ∈ KSV.order) : swap r ∈ KSV.order := by
  obtain ⟨q,rfl⟩ := KSV.listed h
  rw [swap_real]; exact KSV.integral _

theorem half_tilt (g : SL(2,ℝ)) : (half*tilt g*half⁻¹).val = swap g.val := by
  change half.val*(tilt g).val*half.val.adjugate = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [half,tilt,swap,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]

theorem level_swap {g : SL(2,ℝ)} (h : g ∈ principal) : half*tilt g*half⁻¹ ∈ principal := by
  obtain ⟨_,r,hr,e⟩ := h
  refine ⟨(half*tilt g*half⁻¹).property,swap r,order_swap hr,?_⟩
  rw [half_tilt,e]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap]

/-- The principal group is normalized by the units of the order. -/
theorem level_conj {q g : SL(2,ℝ)} (hq : q.val ∈ KSV.order) (h : g ∈ principal) : q*g*q⁻¹ ∈ principal := by
  obtain ⟨_,r,hr,e⟩ := h
  have n : (-1:ℝ) ∈ KSV.integers := ⟨-1,0,0,by simp⟩
  have a : (q⁻¹).val ∈ KSV.order := by
    change q.val.adjugate ∈ _
    rw [adjugate_eq]
    exact order_add (order_scalar (order_trace hq)) (order_smul n hq)
  refine ⟨(q*g*q⁻¹).property,q.val*r*(q⁻¹).val,order_mul (order_mul hq hr) a,?_⟩
  change q.val*g.val*(q⁻¹).val = _
  have i : q.val*(q⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel q)
  rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,i,Matrix.mul_smul,Matrix.smul_mul]

theorem signed_conj {q g : SL(2,ℝ)} (hq : q.val ∈ KSV.order) (h : g ∈ signed) : q*g*q⁻¹ ∈ signed := by
  rcases h with h|h
  · exact Or.inl (level_conj hq h)
  · right; simpa using level_conj hq h

theorem signed_swap {g : SL(2,ℝ)} (h : g ∈ signed) : half*tilt g*half⁻¹ ∈ signed := by
  rcases h with h|h
  · exact Or.inl (level_swap h)
  · right; simpa [tilt_neg] using level_swap h

/-- The walls normalize the deck group. -/
theorem signed_wall (w : Fin 3) {g : SL(2,ℝ)} (h : g ∈ signed) :
    wallMatrix w*tilt g*(wallMatrix w)⁻¹ ∈ signed := by
  have e (v : Fin 3) : (seen (DeckFrame.wall v)).pos = false := by rw [seen_pos]; fin_cases v <;> rfl
  let q : SL(2,ℝ) := ⟨realMatrix (seen (DeckFrame.wall w)).q,(realMatrix_det _).trans (seen (DeckFrame.wall w)).unit⟩
  have hp : plane (seen (DeckFrame.wall w)) = q*half := by rw [plane,e]; rfl
  have k : wallMatrix w*tilt g*(wallMatrix w)⁻¹ = q*(half*tilt g*half⁻¹)*q⁻¹ := by
    have hw := wall_matrix w
    rw [hp] at hw
    rcases hw with hw|hw
    · rw [←hw]; group
    · have : wallMatrix w = -(q*half) := by rw [hw,neg_neg]
      rw [this,inv_neg]; simp only [neg_mul,mul_neg,neg_neg]; group
  rw [k]
  exact signed_conj (KSV.integral _) (signed_swap h)

theorem signed_word (l : List (Fin 3)) {g : SL(2,ℝ)} (h : g ∈ signed) :
    wordMatrix l*tiltBy (l.length % 2 == 0) g*(wordMatrix l)⁻¹ ∈ signed := by
  induction l with
  | nil => simpa [wordMatrix,tiltBy] using h
  | cons w l ih =>
    have k := signed_wall w ih
    have e : wordMatrix (w::l)*tiltBy ((w::l).length % 2 == 0) g*(wordMatrix (w::l))⁻¹ =
        wallMatrix w*tilt (wordMatrix l*tiltBy (l.length % 2 == 0) g*(wordMatrix l)⁻¹)*(wallMatrix w)⁻¹ := by
      have t : tiltBy ((w::l).length % 2 == 0) g = tilt (tiltBy (l.length % 2 == 0) g) := by
        rcases Nat.mod_two_eq_zero_or_one l.length with h|h
        · have k : (l.length+1)%2 = 1 := by omega
          simp [tiltBy,h,k]
        · have k : (l.length+1)%2 = 0 := by omega
          simp [tiltBy,h,k,tilt_tilt]
      rw [t,wordMatrix,map_mul,map_mul,map_inv]; group
    rw [e]; exact k

section Lifts
variable {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

theorem curve_deck (i : Fin 21) : vertical L ∈ deck (curveFrame ref i) := by
  have h : axisFrame ref*vertical L*(axisFrame ref)⁻¹ ∈ signed := (glide_axis ref).choose_spec.2.2
  have k := signed_word (curveWord i) h
  rw [curve_even i] at k
  rw [deck_mem]
  have e : curveFrame ref i*vertical L*(curveFrame ref i)⁻¹ =
      wordMatrix (curveWord i)*(axisFrame ref*vertical L*(axisFrame ref)⁻¹)*(wordMatrix (curveWord i))⁻¹ := by
    rw [curveFrame]; group
  rw [e]; exact k

/-- The coverings along the 21 curves. -/
def curveLift (i : Fin 21) : Lift L u.area := axisLift u ref (curveFrame ref i) (curve_deck ref i)

theorem curveLift_curve (i : Fin 21) (s : ℝ) : (curveLift u ref i).proj (point s 0) = curve u ref i s := rfl
end Lifts

#print axioms curveLift
#print axioms symmetry_curves
end
end Klein.Core.Cylinder
