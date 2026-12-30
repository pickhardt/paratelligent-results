import NTriangle

/-! # The lifted boundary polygon
A closed chain of arcs with nontrivial word lifts to a polygon in the covering plane
that is invariant under a translation. In coordinates in which that translation is
standard, the sides and corners are those required by the angle estimates. The only
geometric input is that the attracting end of the translation lies on the inner side
of every edge. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Darts.Strip Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

attribute [local instance] Sheets.grp

/-! ### Motions -/
namespace Motion

def comp (M N : Motion) : Motion where
  L := N.L.trans M.L
  time p := (M.time _).trans (N.time p)
  inner p q := (M.inner _ _).trans (N.inner p q)
  volume p q r := (M.volume _ _ _).trans (N.volume p q r)

def inv (M : Motion) : Motion where
  L := M.L.symm
  time p := by rw [←M.time,M.L.apply_symm_apply]
  inner p q := by rw [←M.inner,M.L.apply_symm_apply,M.L.apply_symm_apply]
  volume p q r := by rw [←M.volume,M.L.apply_symm_apply,M.L.apply_symm_apply,M.L.apply_symm_apply]

/-- The reflection of the plane, applied when the side is reversed. -/
def mirror (b : Bool) (p : Space) : Space := (p.1,orientVec b p.2)

theorem mirror_mirror (b : Bool) (p : Space) : mirror b (mirror b p) = p := by
  cases b <;> simp [mirror,orientVec]

theorem mirror_lor (b : Bool) (p q : Space) : lor (mirror b p) (mirror b q) = lor p q := by
  simp only [lor,mirror,sign_dot]

def mirrorSign (b : Bool) : ℝ := if b then -1 else 1

theorem mirror_det (b : Bool) (p q r : Space) : det3 (mirror b p) (mirror b q) (mirror b r) = mirrorSign b*det3 p q r := by
  cases b
  · simp [mirror,orientVec,mirrorSign]
  · simp [mirror,orientVec,mirrorSign,det3,Lifted.det]; ring

def mirrorMap (b : Bool) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := mirror b
      map_add' p q := by cases b <;> ext <;> simp [mirror,orientVec]; ring
      map_smul' c p := by cases b <;> ext <;> simp [mirror,orientVec]
      invFun := mirror b
      left_inv := mirror_mirror b
      right_inv := mirror_mirror b }

theorem mirrorMap_apply (b : Bool) (p : Space) : mirrorMap b p = mirror b p := rfl

def flip (b : Bool) (M : Motion) : Motion where
  L := ((mirrorMap b).trans M.L).trans (mirrorMap b)
  time p := by
    have u (q : Space) : upper (mirror b q) ↔ upper q := by
      rw [upper,upper,mirror_lor]; rfl
    exact (u _).trans ((M.time _).trans (u p))
  inner p q := (mirror_lor b _ _).trans ((M.inner _ _).trans (mirror_lor b p q))
  volume p q r := by
    change det3 (mirror b (M.L (mirror b p))) (mirror b (M.L (mirror b q))) (mirror b (M.L (mirror b r))) = _
    rw [mirror_det,M.volume,mirror_det]
    cases b <;> simp [mirrorSign]

theorem flip_apply (b : Bool) (M : Motion) (p : Space) : (M.flip b).L p = mirror b (M.L (mirror b p)) := rfl

/-- The rotation taking `v` to `±` the second coordinate direction. -/
def rotor (v : V) (hv : Lifted.unit v) (c : ℝ) (hc : c*c = 1) : Motion where
  L := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1,c*(v.2*p.2.1-v.1*p.2.2),c*(v.1*p.2.1+v.2*p.2.2))
      map_add' p q := by ext <;> simp <;> ring
      map_smul' r p := by ext <;> simp <;> ring
      invFun := fun p => (p.1,c*(v.2*p.2.1+v.1*p.2.2),c*(-v.1*p.2.1+v.2*p.2.2))
      left_inv p := by
        have h : v.1*v.1+v.2*v.2 = 1 := hv
        ext
        · rfl
        · dsimp only; linear_combination p.2.1*(v.1*v.1+v.2*v.2)*hc+p.2.1*h
        · dsimp only; linear_combination p.2.2*(v.1*v.1+v.2*v.2)*hc+p.2.2*h
      right_inv p := by
        have h : v.1*v.1+v.2*v.2 = 1 := hv
        ext
        · rfl
        · dsimp only; linear_combination p.2.1*(v.1*v.1+v.2*v.2)*hc+p.2.1*h
        · dsimp only; linear_combination p.2.2*(v.1*v.1+v.2*v.2)*hc+p.2.2*h }
  time p := by
    have h : v.1*v.1+v.2*v.2 = 1 := hv
    refine and_congr (Eq.congr_left ?_) Iff.rfl
    change p.1*p.1-((c*(v.2*p.2.1-v.1*p.2.2))*(c*(v.2*p.2.1-v.1*p.2.2))+(c*(v.1*p.2.1+v.2*p.2.2))*(c*(v.1*p.2.1+v.2*p.2.2))) = p.1*p.1-(p.2.1*p.2.1+p.2.2*p.2.2)
    linear_combination -(p.2.1*p.2.1+p.2.2*p.2.2)*(v.1*v.1+v.2*v.2)*hc-(p.2.1*p.2.1+p.2.2*p.2.2)*h
  inner p q := by
    have h : v.1*v.1+v.2*v.2 = 1 := hv
    change p.1*q.1-((c*(v.2*p.2.1-v.1*p.2.2))*(c*(v.2*q.2.1-v.1*q.2.2))+(c*(v.1*p.2.1+v.2*p.2.2))*(c*(v.1*q.2.1+v.2*q.2.2))) = p.1*q.1-(p.2.1*q.2.1+p.2.2*q.2.2)
    linear_combination -(p.2.1*q.2.1+p.2.2*q.2.2)*(v.1*v.1+v.2*v.2)*hc-(p.2.1*q.2.1+p.2.2*q.2.2)*h
  volume p q r := by
    have h : v.1*v.1+v.2*v.2 = 1 := hv
    have d (x y : V) : Lifted.det (c*(v.2*x.1-v.1*x.2),c*(v.1*x.1+v.2*x.2)) (c*(v.2*y.1-v.1*y.2),c*(v.1*y.1+v.2*y.2)) = Lifted.det x y := by
      simp only [Lifted.det]
      linear_combination (x.1*y.2-x.2*y.1)*(v.1*v.1+v.2*v.2)*hc+(x.1*y.2-x.2*y.1)*h
    change p.1*Lifted.det _ _-q.1*Lifted.det _ _+r.1*Lifted.det _ _ = _
    erw [d q.2 r.2,d p.2 r.2,d p.2 q.2]
    rfl

theorem rotor_apply (v : V) (hv : Lifted.unit v) (c : ℝ) (hc : c*c = 1) (p : Space) :
    (rotor v hv c hc).L p = (p.1,c*(v.2*p.2.1-v.1*p.2.2),c*(v.1*p.2.1+v.2*p.2.2)) := rfl

/-- A motion takes future lightlike vectors to future lightlike vectors. -/
theorem future (M : Motion) {e : Space} (h : lor e e = 0) (pos : 0 < e.1) : lor (M.L e) (M.L e) = 0 ∧ 0 < (M.L e).1 := by
  have z := (M.inner e e).trans h
  refine ⟨z,?_⟩
  have u : upper (M.L Lifted.base) := (M.time _).mpr baseOk
  have p : 0 < lor (M.L Lifted.base) (M.L e) := by
    rw [M.inner]; simpa [lor,Lifted.dot,Lifted.base] using pos
  set p' := M.L Lifted.base
  set q := M.L e
  by_contra! n
  obtain ⟨u1,u2⟩ := u
  simp only [lor,Lifted.dot] at u1 z p
  have cs : (p'.2.1*q.2.1+p'.2.2*q.2.2)^2 ≤ (p'.2.1*p'.2.1+p'.2.2*p'.2.2)*(q.2.1*q.2.1+q.2.2*q.2.2) := by
    nlinarith [sq_nonneg (p'.2.1*q.2.2-p'.2.2*q.2.1)]
  have f : (p'.1*q.1)^2 < (p'.2.1*q.2.1+p'.2.2*q.2.2)^2 := by
    have : p'.1*q.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos u2.le n
    nlinarith
  nlinarith [sq_nonneg q.1]

end Motion

/-! ### Translations along an axis -/

/-- A motion that shifts a line is determined. -/
theorem shift_frame (Φ : Motion) {v : V} (hv : Lifted.unit v) (d : ℝ) (key : ∀ r, Φ.L (ray r v) = ray (r+d) v) :
    Φ.L Lifted.base = ray d v ∧ Φ.L (0,v) = (sinh d,cosh d*v.1,cosh d*v.2) ∧ Φ.L (upright v) = upright v := by
  have k0 := key 0
  have k1 := key 1
  rw [show ray 0 v = Lifted.base by simp [ray,Lifted.base],zero_add] at k0
  have r1 : ray 1 v = cosh 1 • Lifted.base+sinh 1 • ((0,v) : Space) := by ext <;> simp [ray,Lifted.base]
  rw [r1,map_add,map_smul,map_smul,k0] at k1
  have s1 : sinh (1:ℝ) ≠ 0 := (sinh_pos_iff.mpr one_pos).ne'
  have k2 : Φ.L (0,v) = (sinh d,cosh d*v.1,cosh d*v.2) := by
    have z := congrArg (fun p => (sinh (1:ℝ))⁻¹ • (p-cosh 1 • ray d v)) k1
    simp only [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ s1,one_smul] at z
    rw [z,add_comm 1 d]
    ext <;> simp [ray,cosh_add,sinh_add] <;> field_simp <;> ring
  refine ⟨k0,k2,normal_unique hv d ?_ ?_ ?_⟩
  · have := Φ.inner Lifted.base (upright v)
    rw [k0] at this
    refine this.trans ?_
    simp [lor,Lifted.dot,Lifted.base,upright]
  · rw [←k2,Φ.inner]
    simp only [lor,Lifted.dot,upright]; ring
  · rw [←k2,show ((cosh d,sinh d*v.1,sinh d*v.2) : Space) = Φ.L Lifted.base from k0.symm,Φ.volume]
    have hv' : v.1*v.1+v.2*v.2 = 1 := hv
    simp only [det3,Lifted.det,Lifted.base,upright]
    linear_combination hv'

theorem rotor_shift (Φ : Motion) {v : V} (hv : Lifted.unit v) (d : ℝ) (key : ∀ r, Φ.L (ray r v) = ray (r+d) v)
    (c : ℝ) (hc : c*c = 1) (p : Space) :
    (Motion.rotor v hv c hc).L (Φ.L p) = translate (c*d) ((Motion.rotor v hv c hc).L p) := by
  obtain ⟨k0,k1,k2⟩ := shift_frame Φ hv d key
  have h : v.1*v.1+v.2*v.2 = 1 := hv
  have split : p = p.1 • Lifted.base+Lifted.dot v p.2 • ((0,v) : Space)+Lifted.det v p.2 • upright v := by
    ext
    · simp [Lifted.base,upright]
    · simp only [Lifted.base,upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
      linear_combination -p.2.1*h
    · simp only [Lifted.base,upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      linear_combination -p.2.2*h
  have sc : cosh (c*d) = cosh d ∧ sinh (c*d) = c*sinh d := by
    have : c = 1 ∨ c = -1 := by
      have : (c-1)*(c+1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with z|z
      · left; linarith
      · right; linarith
    rcases this with rfl|rfl <;> simp
  have im : Φ.L p = p.1 • ray d v+Lifted.dot v p.2 • ((sinh d,cosh d*v.1,cosh d*v.2) : Space)+Lifted.det v p.2 • upright v := by
    conv_lhs => rw [split]
    rw [map_add,map_add,map_smul,map_smul,map_smul,k0,k1,k2]
  rw [im,Motion.rotor_apply,Motion.rotor_apply,translate,sc.1,sc.2]
  ext
  · simp only [ray,upright,Lifted.dot,Lifted.det,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -(sinh d*(v.1*p.2.1+v.2*p.2.2))*hc
  · simp only [ray,upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    linear_combination c*(v.2*p.2.1-v.1*p.2.2)*h
  · simp only [ray,upright,Lifted.dot,Lifted.det,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    linear_combination c*(p.1*sinh d+cosh d*(v.1*p.2.1+v.2*p.2.2))*h

theorem mirror_translate (b : Bool) (L : ℝ) (p : Space) :
    Motion.mirror b (translate (Motion.mirrorSign b*L) p) = translate L (Motion.mirror b p) := by
  cases b <;> simp [Motion.mirror,Motion.mirrorSign,orientVec,translate]; ring_nf

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} {i j k : ℕ}

/-- Coordinates in which a deck element is a standard translation. -/
theorem standard_exists (J : Frames a) (g : D.Γ) (b : Bool) :
    ∃ M : Motion, ∀ p, M.L ((J.T g).L p) = translate (Motion.mirrorSign b*D.length g) (M.L p) := by
  obtain ⟨z,hz⟩ := D.power g
  set n := D.root g
  set k := D.laps g
  have hv : Lifted.unit (C.tangent n 0) := C.speed n 0
  let A : Motion := (J.T z).comp (J.F (C.path n 0))
  let Φ : Motion := A.inv.comp ((J.T g).comp A)
  have key (r : ℝ) : Φ.L (ray r (C.tangent n 0)) = ray (r+k*l n) (C.tangent n 0) := by
    change A.L.symm ((J.T g).L ((J.T z).L ((J.F (C.path n 0)).L _))) = _
    rw [A.L.symm_apply_eq]
    change _ = (J.T z).L ((J.F (C.path n 0)).L _)
    rw [←J.lift,←J.lift,←J.mul]
    have e : g*z = z*D.axis n^k := by rw [hz]; group
    rw [e,J.mul]
    exact congrArg _ ((J.axis n).zpow k r)
  let c : ℝ := Motion.mirrorSign b*(if 0 ≤ k then 1 else -1)
  have hc : c*c = 1 := by cases b <;> simp only [c,Motion.mirrorSign] <;> split_ifs <;> norm_num
  have cd : c*(k*l n) = Motion.mirrorSign b*D.length g := by
    rw [D.period,Nat.cast_natAbs,mul_assoc]
    congr 1
    split_ifs with s
    · rw [abs_of_nonneg s]; ring
    · rw [abs_of_neg (not_le.mp s)]; push_cast; ring
  refine ⟨(Motion.rotor _ hv c hc).comp A.inv,fun p => ?_⟩
  have := rotor_shift Φ hv _ key c hc (A.L.symm p)
  rw [cd] at this
  change (Motion.rotor _ hv c hc).L (A.L.symm ((J.T g).L p)) = translate _ ((Motion.rotor _ hv c hc).L (A.L.symm p))
  rw [←this]
  change _ = (Motion.rotor _ hv c hc).L (A.L.symm ((J.T g).L (A.L (A.L.symm p))))
  rw [A.L.apply_symm_apply]

/-! ### The polygon -/
section
variable (m : Marks C i j k) (J : Frames a)

/-- The deck element of one arc. -/
def arcStep (m : Marks C i j k) (a : Anchored D) (y : Arc) : D.Γ := a.sheets.step m y

/-- The deck element reached after `t` arcs. -/
def along (m : Marks C i j k) (a : Anchored D) (x : ℕ → Arc) : ℕ → D.Γ
  | 0 => 1
  | t+1 => along m a x t*arcStep m a (x t)

/-- The frame at the start of the arc `t` of the lifted polygon. -/
def vertexFrame (x : ℕ → Arc) (t : ℕ) : Motion := (J.T (along m a x t)).comp (J.F (m.pathAt (x t) 0))

/-- The attracting end of the word lies on the inner side of every edge of the lifted polygon. -/
def Inner (side : Bool) (x : ℕ → Arc) (n : ℕ) : Prop :=
  ∀ e : Space, lor e e = 0 → 0 < e.1 → (J.T (along m a x n)).L e = exp (D.length (along m a x n)) • e →
    ∀ t < n, 0 < Motion.mirrorSign side*det3 ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) e

theorem edge (d : Bool) (x : ℕ → Arc) (next : ∀ t, x (t+1) = m.after d (x t)) (t : ℕ) :
    (vertexFrame m J x (t+1)).L Lifted.base = Darts.Project.flow ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) (m.width (x t)) ∧
    (vertexFrame m J x (t+1)).L (0,inward m (x t)) = velocity ((vertexFrame m J x t).L Lifted.base) ((vertexFrame m J x t).L (0,outward m (x t))) (m.width (x t)) := by
  have p : m.pathAt (x t) (m.width (x t)) = m.pathAt (x (t+1)) 0 := by rw [next]; exact m.consecutive d (x t)
  have h (q : Space) : (vertexFrame m J x (t+1)).L q =
      (vertexFrame m J x t).L (J.change (m.pathAt (x t) 0) (a.sheets.step m (x t)) (m.pathAt (x t) (m.width (x t))) q) := by
    change (J.T (along m a x t*arcStep m a (x t))).L _ = (J.T (along m a x t)).L ((J.F _).L _)
    rw [J.eq,←J.mul,p]; rfl
  have base : J.change (m.pathAt (x t) 0) (a.sheets.step m (x t)) (m.pathAt (x t) (m.width (x t))) Lifted.base =
      (cosh (m.width (x t)),sinh (m.width (x t))*(outward m (x t)).1,sinh (m.width (x t))*(outward m (x t)).2) := by
    have z : m.atTime (x t) 0 = (m.interval (x t).1).r := by
      rw [Marks.atTime,Darts.advance]; split <;> simp
    have q := J.carryBase (Marks.carrier (i:=i) (j:=j) (k:=k) (x t).1) (m.interval (x t).1).r (m.atTime (x t) (m.width (x t))) (m.backwards (x t)) (m.width (x t)) rfl
    rw [Marks.pathAt,Marks.pathAt,z]; exact q
  constructor
  · rw [h,base,show ((cosh (m.width (x t)),sinh (m.width (x t))*(outward m (x t)).1,sinh (m.width (x t))*(outward m (x t)).2) : Space) =
      cosh (m.width (x t)) • Lifted.base+sinh (m.width (x t)) • ((0,outward m (x t)) : Space) by ext <;> simp [Lifted.base],map_add,map_smul,map_smul]
    rfl
  · rw [h,(arc_carry m J (x t)).1,show ((sinh (m.width (x t)),cosh (m.width (x t))*(outward m (x t)).1,cosh (m.width (x t))*(outward m (x t)).2) : Space) =
      cosh (m.width (x t)) • ((0,outward m (x t)) : Space)+sinh (m.width (x t)) • Lifted.base by ext <;> simp [Lifted.base],map_add,map_smul,map_smul]
    rfl

theorem rotate_index {n : ℕ} [NeZero n] (u : Fin n) :
    ((finRotate n u = 0 ∧ u.val+1 = n) ∨ (finRotate n u ≠ 0 ∧ (finRotate n u).val = u.val+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases Nat.lt_or_ge u.val n with h|h
  · right
    have e : (finRotate (n+1) u).val = u.val+1 := by
      rw [coe_finRotate_of_ne_last]; intro z; rw [z] at h; simp at h
    refine ⟨fun z => ?_,e⟩
    rw [z] at e; simp at e
  · left
    have e : u = Fin.last n := Fin.ext (by simpa using le_antisymm (Nat.lt_succ_iff.mp u.isLt) h)
    subst e
    exact ⟨finRotate_last,by simp⟩

/-- The normalized lift of a closed chain of arcs. -/
theorem lifts_exist (side : Bool) (x : ℕ → Arc) (n : ℕ) [NeZero n] (next : ∀ t, x (t+1) = m.after side (x t)) (closed : x n = x 0)
    (I : Inner m J side x n) :
    Nonempty (Lifts m side (List.ofFn fun t : Fin n => x t.val) n (D.length (along m a x n))) := by
  obtain ⟨M,hM⟩ := standard_exists J (along m a x n) side
  set L := D.length (along m a x n) with hL
  let q (v : Fin n) : ℕ := ((finRotate n).symm v).val
  have hq (v : Fin n) : (v = 0 ∧ q v+1 = n) ∨ (v ≠ 0 ∧ v.val = q v+1) := by
    have := rotate_index ((finRotate n).symm v)
    rwa [Equiv.apply_symm_apply] at this
  have hq' (v : Fin n) : q (finRotate n v) = v.val := congrArg Fin.val ((finRotate n).symm_apply_apply v)
  let W (t : ℕ) : Motion := (M.comp (vertexFrame m J x t)).flip side
  have Wb (t : ℕ) (p : Space) : (W t).L p = Motion.mirror side (M.L ((vertexFrame m J x t).L (Motion.mirror side p))) := rfl
  have mb : Motion.mirror side Lifted.base = Lifted.base := by cases side <;> simp [Motion.mirror,orientVec,Lifted.base]
  have wrap (p : Space) : (W n).L p = translate L ((W 0).L p) := by
    rw [Wb,Wb,←mirror_translate,←hM]
    congr 2
    change (J.T _).L ((J.F (m.pathAt (x n) 0)).L _) = (J.T _).L ((J.T 1).L ((J.F (m.pathAt (x 0) 0)).L _))
    rw [closed,J.one]
  have lead (t : ℕ) (p : Space) : (W (t+1)).L p = Motion.mirror side (M.L ((vertexFrame m J x (t+1)).L (Motion.mirror side p))) := rfl
  -- the arc before the arc `t`
  have before (v : Fin n) : leave m side (x (q ((finRotate n).symm v))) = orientVec side (outward m (x (q v))) := by
    have : x (q v) = m.after side (x (q ((finRotate n).symm v))) := by
      rw [←next]
      have : q v = ((finRotate n).symm v).val := rfl
      rcases hq ((finRotate n).symm v) with ⟨z,e⟩|⟨z,e⟩
      · rw [e,closed,this,z]; rfl
      · rw [this,e]
    rw [leave,(corner_vectors m side _).2,this]
  have stepped (t : ℕ) : (W (t+1)).L Lifted.base = Darts.Project.flow ((W t).L Lifted.base) ((W t).L (0,orientVec side (outward m (x t)))) (m.width (x t)) ∧
      (W (t+1)).L (0,orientVec side (inward m (x t))) = velocity ((W t).L Lifted.base) ((W t).L (0,orientVec side (outward m (x t)))) (m.width (x t)) := by
    obtain ⟨e1,e2⟩ := edge m J side x next t
    have mo (u : V) : Motion.mirror side (0,orientVec side u) = (0,u) := by cases side <;> simp [Motion.mirror,orientVec]
    have lin (r s : ℝ) (p u : Space) : Motion.mirror side (M.L (r • p+s • u)) = r • Motion.mirror side (M.L p)+s • Motion.mirror side (M.L u) := by
      rw [map_add,map_smul,map_smul,←Motion.mirrorMap_apply,map_add,map_smul,map_smul]; rfl
    constructor
    · rw [Wb,Wb,Wb,mb,mo,e1]; exact lin _ _ _ _
    · rw [Wb,Wb,Wb,mb,mo,mo,e2]; exact lin _ _ _ _
  have turn (v : Fin n) (p : Space) : (W (q v+1)).L p = translate (Strip.seam v*L) ((W (q (finRotate n v))).L p) := by
    rw [hq']
    rcases hq v with ⟨z,e⟩|⟨z,e⟩
    · rw [e,wrap,z]; simp [Strip.seam]
    · rw [←e]; simp [Strip.seam,z,translate]
  refine ⟨⟨fun v => x (q v),?_,fun v => W (q v),fun v => ?_,fun v => ?_,fun v => ?_⟩⟩
  · exact Equiv.Perm.ofFn_comp_perm (finRotate n).symm (fun t : Fin n => x t.val)
  · let e : Space := M.L.symm (Motion.mirror side infinity)
    have li : lor (Motion.mirror side infinity) (Motion.mirror side infinity) = 0 := by
      rw [Motion.mirror_lor]; simp [infinity,lor,Lifted.dot]
    obtain ⟨e1,e2⟩ := M.inv.future (e := Motion.mirror side infinity) li (by simp [Motion.mirror,infinity])
    have e3 : (J.T (along m a x n)).L e = exp L • e := by
      apply M.L.injective
      rw [hM,map_smul]
      change translate _ (M.L (M.L.symm _)) = exp L • M.L (M.L.symm _)
      rw [M.L.apply_symm_apply]
      cases side <;> ext <;> simp [Motion.mirror,Motion.mirrorSign,infinity,orientVec,translate,←cosh_add_sinh,add_comm]
    have k := I e e1 e2 e3 (q v) ((finRotate n).symm v).isLt
    have me : infinity = Motion.mirror side (M.L e) := by
      change _ = Motion.mirror side (M.L (M.L.symm _)); rw [M.L.apply_symm_apply,Motion.mirror_mirror]
    have hh : heading m side (fun v => x (q v)) v = orientVec side (outward m (x (q v))) := before v
    have mo (u : V) : Motion.mirror side (0,orientVec side u) = (0,u) := by cases side <;> simp [Motion.mirror,orientVec]
    rw [hh,Wb,Wb,mb,mo,me,Motion.mirror_det,M.volume]
    exact k
  · rw [show heading m side (fun v => x (q v)) v = orientVec side (outward m (x (q v))) from before v]
    exact (stepped (q v)).1.symm.trans (turn v _)
  · rw [show heading m side (fun v => x (q v)) v = orientVec side (outward m (x (q v))) from before v]
    have en : enter m side (x (q v)) = orientVec side (inward m (x (q v))) := by rw [enter,(corner_vectors m side _).1]
    rw [en]
    exact (stepped (q v)).2.symm.trans (turn v _)
end

#print axioms lifts_exist
end
end Klein.Pants.Weave.Paving
