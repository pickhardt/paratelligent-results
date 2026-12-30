import BSurface

/-! # The angles of a contractible geodesic triangle
Three arcs of the curves whose word is trivial close up to a geodesic triangle in the
covering plane. The law of cosines for the angles gives the bound on its angle sum. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

attribute [local instance] Sheets.grp

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} {i j k : ℕ}

/-- The unit normal of the line through the base point with direction `u`. -/
def upright (u : V) : Space := (0,-u.2,u.1)

theorem reverse_dot (u v : V) (b : Bool) : Lifted.dot (reverseDir u b) (reverseDir v b) = Lifted.dot u v := by
  cases b <;> simp [reverseDir,Lifted.dot]

/-- A vector is determined by its products with a moving frame. -/
theorem normal_unique {u : V} (hu : Lifted.unit u) (d : ℝ) {x : Space} (p : lor (cosh d,sinh d*u.1,sinh d*u.2) x = 0)
    (q : lor (sinh d,cosh d*u.1,cosh d*u.2) x = 0)
    (o : det3 (cosh d,sinh d*u.1,sinh d*u.2) (sinh d,cosh d*u.1,cosh d*u.2) x = 1) : x = upright u := by
  obtain ⟨x0,x1,x2⟩ := x
  have hu' : u.1*u.1+u.2*u.2 = 1 := hu
  have h := cosh_sq_sub_sinh_sq d
  simp only [lor,Lifted.dot] at p q
  simp only [det3,Lifted.det] at o
  have z : x0 = 0 := by linear_combination cosh d*p-sinh d*q-x0*h
  subst z
  have t : u.1*x1+u.2*x2 = 0 := by linear_combination sinh d*p-cosh d*q-(u.1*x1+u.2*x2)*h
  have n : u.1*x2-u.2*x1 = 1 := by linear_combination o-(u.1*x2-u.2*x1)*h
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change x1 = -u.2
    linear_combination -x1*hu'+u.1*t-u.2*n
  · change x2 = u.1
    linear_combination -x2*hu'+u.2*t+u.1*n

namespace Frames
variable (J : Frames a)

/-- Moving the frame along a closed geodesic. -/
theorem carry (n : ℕ) (s t : ℝ) (b : Bool) (w : ℝ) (e : t = Darts.advance s w b) :
    let Φ := J.change (C.path n s) ((a.coding.sheet n s)⁻¹*a.coding.sheet n t) (C.path n t)
    let u := reverseDir (C.tangent n s) b
    let v := reverseDir (C.tangent n t) b
    Φ (0,v) = (sinh w,cosh w*u.1,cosh w*u.2) ∧ Φ (upright v) = upright u := by
  intro Φ u v
  have key (r : ℝ) : Φ (ray (r-t) (C.tangent n t)) = ray (r-s) (C.tangent n s) := by
    apply (J.F (C.path n s)).L.injective
    apply (J.T (a.coding.sheet n s)).L.injective
    rw [J.eq,←J.mul,mul_inv_cancel_left,J.move,J.move]
  have k0 := key t
  have k1 := key (t+1)
  rw [sub_self,show ray 0 (C.tangent n t) = Lifted.base by simp [ray,Lifted.base]] at k0
  have r1 : ray (t+1-t) (C.tangent n t) = cosh 1 • Lifted.base+sinh 1 • ((0,C.tangent n t) : Space) := by
    ext <;> simp [ray,Lifted.base]
  rw [r1,map_add,map_smul,map_smul,k0] at k1
  have s1 : sinh (1:ℝ) ≠ 0 := (sinh_pos_iff.mpr one_pos).ne'
  have k2 : Φ (0,C.tangent n t) = (sinh (t-s),cosh (t-s)*(C.tangent n s).1,cosh (t-s)*(C.tangent n s).2) := by
    have z := congrArg (fun p => (sinh (1:ℝ))⁻¹ • (p-cosh 1 • ray (t-s) (C.tangent n s))) k1
    simp only [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ s1,one_smul] at z
    rw [z,show t+1-s = (t-s)+1 by ring]
    ext <;> simp [ray,cosh_add,sinh_add] <;> field_simp <;> ring
  have un : Lifted.unit (C.tangent n s) := C.speed n s
  have vn : Lifted.unit (C.tangent n t) := C.speed n t
  have vn' : (C.tangent n t).1*(C.tangent n t).1+(C.tangent n t).2*(C.tangent n t).2 = 1 := vn
  have cross : Φ (upright (C.tangent n t)) = upright (C.tangent n s) := by
    refine normal_unique un (t-s) ?_ ?_ ?_
    · have := J.isometry (C.path n s) ((a.coding.sheet n s)⁻¹*a.coding.sheet n t) (C.path n t) Lifted.base (upright (C.tangent n t))
      change lor (Φ _) (Φ _) = _ at this
      rw [k0] at this
      refine this.trans ?_
      simp [lor,Lifted.dot,Lifted.base,upright]
    · rw [←k2]
      refine (J.isometry (C.path n s) _ (C.path n t) _ _).trans ?_
      simp only [lor,Lifted.dot,upright]; ring
    · rw [←k2,show ((cosh (t-s),sinh (t-s)*(C.tangent n s).1,sinh (t-s)*(C.tangent n s).2) : Space) = Φ Lifted.base from k0.symm]
      refine (J.oriented (C.path n s) _ (C.path n t) _ _ _).trans ?_
      simp only [det3,Lifted.det,Lifted.base,upright]
      linear_combination vn'
  cases b
  · have d : t-s = w := by rw [e]; simp [Darts.advance]
    refine ⟨?_,cross⟩
    rw [←d]; exact k2
  · have d : t-s = -w := by rw [e]; simp [Darts.advance]
    rw [d,sinh_neg,cosh_neg] at k2
    have nv : ((0,v) : Space) = -(0,C.tangent n t) := by ext <;> simp [v,reverseDir]
    have cv : upright v = -upright (C.tangent n t) := by ext <;> simp [v,reverseDir,upright]
    have cu : upright u = -upright (C.tangent n s) := by ext <;> simp [u,reverseDir,upright]
    refine ⟨?_,by rw [cv,cu,map_neg,cross]⟩
    rw [nv,map_neg,k2]
    ext <;> simp [u,reverseDir]

theorem carryBase (n : ℕ) (s t : ℝ) (b : Bool) (w : ℝ) (e : t = Darts.advance s w b) :
    J.change (C.path n s) ((a.coding.sheet n s)⁻¹*a.coding.sheet n t) (C.path n t) Lifted.base =
      (cosh w,sinh w*(reverseDir (C.tangent n s) b).1,sinh w*(reverseDir (C.tangent n s) b).2) := by
  have key : J.change (C.path n s) ((a.coding.sheet n s)⁻¹*a.coding.sheet n t) (C.path n t) (ray (t-t) (C.tangent n t)) = ray (t-s) (C.tangent n s) := by
    apply (J.F (C.path n s)).L.injective
    apply (J.T (a.coding.sheet n s)).L.injective
    rw [J.eq,←J.mul,mul_inv_cancel_left,J.move,J.move]
  rw [sub_self,show ray 0 (C.tangent n t) = Lifted.base by simp [ray,Lifted.base]] at key
  rw [key]
  cases b
  · rw [show t-s = w by rw [e]; simp [Darts.advance]]; rfl
  · rw [show t-s = -w by rw [e]; simp [Darts.advance]]; simp [ray,reverseDir]

theorem change_comp (x y z : C.Point) (g h : D.Γ) (p : Space) :
    J.change x g y (J.change y h z p) = J.change x (g*h) z p := by
  apply (J.F x).L.injective
  rw [J.eq,J.eq,J.eq,J.mul]

end Frames

/-! ### Arcs -/
variable (m : Marks C i j k)

/-- The direction in which an arc leaves its first vertex. -/
def outward (x : Arc) : V := reverseDir (C.tangent (Marks.carrier (i:=i) (j:=j) (k:=k) x.1) (m.interval x.1).r) (m.backwards x)
/-- The direction in which an arc arrives at its last vertex. -/
def inward (x : Arc) : V := reverseDir (C.tangent (Marks.carrier (i:=i) (j:=j) (k:=k) x.1) (m.interval x.1).s) (m.backwards x)

theorem outward_unit (x : Arc) : Lifted.unit (outward m x) := by
  rw [Lifted.unit,outward,reverse_dot]; exact C.speed _ _
theorem inward_unit (x : Arc) : Lifted.unit (inward m x) := by
  rw [Lifted.unit,inward,reverse_dot]; exact C.speed _ _

theorem corner_vectors (d : Bool) (x : Arc) :
    reverseDir (m.crossing x.1).enter (m.backwards x) = inward m x ∧
    reverseDir (m.crossing x.1).leave (m.backwards (m.after d x)) = outward m (m.after d x) := by
  obtain ⟨t,b⟩ := x
  fin_cases t <;> exact ⟨rfl,rfl⟩

theorem arrive (x : Arc) : reverseDir (C.tangent (Marks.carrier (i:=i) (j:=j) (k:=k) x.1) (m.atTime x (m.width x))) (m.backwards x) = inward m x := by
  rw [inward]
  congr 1
  obtain ⟨t,b⟩ := x
  let n := Marks.carrier (i:=i) (j:=j) (k:=k) t
  let u := m.interval t
  have per := periodic_tangent C n
  rw [Marks.atTime,Marks.widthAt]
  change C.tangent n (Darts.advance u.r (u.width b) (b ^^ m.swap t)) = C.tangent n u.s
  have up : C.tangent n (u.r+arc (l n) u.r u.s) = C.tangent n u.s := by
    unfold arc; split
    · rw [add_sub_cancel]
    · rw [show u.r+(u.s-u.r+l n) = u.s+l n by ring,per]
  have back : C.tangent n (u.r-(l n-arc (l n) u.r u.s)) = C.tangent n u.s := by
    rw [show u.r-(l n-arc (l n) u.r u.s) = u.r+arc (l n) u.r u.s-l n by ring,per.sub_eq,up]
  cases h : m.swap t with
  | false =>
    cases b
    · exact up
    · simpa [Darts.advance,Interval.width,sub_eq_add_neg] using back
  | true =>
    have e : u.r = u.s := m.swapped t h
    cases b
    · simpa [Darts.advance,Interval.width,arc,e,←sub_eq_add_neg] using per.sub_eq u.s
    · simp [Darts.advance,Interval.width,arc,e]

/-- The change of frame along an arc. -/
theorem arc_carry (J : Frames a) (x : Arc) :
    let Φ := J.change (m.pathAt x 0) (a.sheets.step m x) (m.pathAt x (m.width x))
    Φ (0,inward m x) = (sinh (m.width x),cosh (m.width x)*(outward m x).1,cosh (m.width x)*(outward m x).2) ∧
      Φ (upright (inward m x)) = upright (outward m x) := by
  have z : m.atTime x 0 = (m.interval x.1).r := by
    rw [Marks.atTime,Darts.advance]; split <;> simp
  have k := J.carry (Marks.carrier (i:=i) (j:=j) (k:=k) x.1) (m.interval x.1).r (m.atTime x (m.width x)) (m.backwards x) (m.width x) rfl
  dsimp only at k
  rw [arrive] at k
  rw [Marks.pathAt,Marks.pathAt,z]
  exact k

/-- The angle law of cosines: the third turn is at least the sum of the first two
unless the total is a full turn. -/
theorem third_turn (J : Frames a) (d : Bool) (x : Arc) (closed : m.after d (m.after d (m.after d x)) = x)
    (one : a.element m [x,m.after d x,m.after d (m.after d x)] = 1) :
    cos (m.rotation d (m.after d (m.after d x))) ≤ cos (m.rotation d x+m.rotation d (m.after d x)) := by
  set y := m.after d x with hy
  set z := m.after d y with hz
  have word : a.sheets.step m x*(a.sheets.step m y*a.sheets.step m z) = 1 := by
    have := one
    simpa [Anchored.element,Sheets.word] using this
  obtain ⟨_,x2⟩ := arc_carry m J x
  obtain ⟨y1,y2⟩ := arc_carry m J y
  obtain ⟨_,z2⟩ := arc_carry m J z
  have vx : m.pathAt x (m.width x) = m.pathAt y 0 := m.consecutive d x
  have vy : m.pathAt y (m.width y) = m.pathAt z 0 := m.consecutive d y
  have vz : m.pathAt z (m.width z) = m.pathAt x 0 := (m.consecutive d z).trans (by rw [closed])
  -- the turns
  have rot (t : Arc) : m.rotation d t = arccos (Lifted.dot (inward m t) (outward m (m.after d t))) := by
    rw [←(corner_vectors m d t).1,←(corner_vectors m d t).2]; rfl
  have side (t : Arc) : decide (Lifted.det (inward m t) (outward m (m.after d t)) < 0) = d := by
    rw [←(corner_vectors m d t).1,←(corner_vectors m d t).2]; exact m.jump d t
  have trig {u v : V} (hu : Lifted.unit u) (hv : Lifted.unit v) :
      cos (arccos (Lifted.dot u v)) = Lifted.dot u v ∧ sin (arccos (Lifted.dot u v)) = |Lifted.det u v| := by
    have e : (Lifted.dot u v)^2+(Lifted.det u v)^2 = 1 := by
      have : (Lifted.dot u v)^2+(Lifted.det u v)^2 = Lifted.dot u u*Lifted.dot v v := by unfold Lifted.dot Lifted.det; ring
      rw [this,show Lifted.dot u u = 1 from hu,show Lifted.dot v v = 1 from hv,one_mul]
    refine ⟨cos_arccos (by nlinarith [sq_nonneg (Lifted.det u v)]) (by nlinarith [sq_nonneg (Lifted.det u v)]),?_⟩
    rw [sin_arccos,←sqrt_sq_eq_abs]; congr 1; linarith
  -- the law of cosines
  have law : Lifted.dot (inward m z) (outward m x) = Lifted.dot (inward m x) (outward m y)*Lifted.dot (inward m y) (outward m z)
      -Lifted.det (inward m x) (outward m y)*Lifted.det (inward m y) (outward m z)*cosh (m.width y) := by
    rw [vx] at x2
    rw [vy] at y1 y2
    rw [vz] at z2
    have cyc : J.change (m.pathAt x 0) (a.sheets.step m x) (m.pathAt y 0)
        (J.change (m.pathAt y 0) (a.sheets.step m y) (m.pathAt z 0) (upright (outward m z))) = upright (inward m z) := by
      rw [←z2,J.change_comp,J.change_comp]
      have word' : (a.sheets.step m x*a.sheets.step m y*a.sheets.step m z : D.Γ) = 1 := (mul_assoc (G:=D.Γ) _ _ _).trans word
      exact (congrArg (fun g : D.Γ => J.change (m.pathAt x 0) g (m.pathAt x 0) (upright (inward m z))) word').trans (J.self _ _)
    have iso := J.isometry (m.pathAt x 0) (a.sheets.step m x) (m.pathAt y 0)
      (J.change (m.pathAt y 0) (a.sheets.step m y) (m.pathAt z 0) (upright (outward m z))) (upright (inward m x))
    rw [cyc,x2] at iso
    have iy : (inward m y).1*(inward m y).1+(inward m y).2*(inward m y).2 = 1 := inward_unit m y
    have split : upright (outward m z) = Lifted.dot (inward m y) (outward m z) • upright (inward m y)
        -Lifted.det (inward m y) (outward m z) • ((0,inward m y) : Space) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [upright]
      · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
        linear_combination (outward m z).2*iy
      · simp only [upright,Lifted.dot,Lifted.det,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
        linear_combination -(outward m z).1*iy
    rw [split,map_sub,map_smul,map_smul,y1,y2] at iso
    simp only [upright,lor,Lifted.dot,Lifted.det,Prod.snd_sub,Prod.fst_sub,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] at iso ⊢
    linear_combination -iso
  have cx := trig (inward_unit m x) (outward_unit m y)
  have cy := trig (inward_unit m y) (outward_unit m z)
  have cz := trig (inward_unit m z) (outward_unit m x)
  have sx := side x
  have sy := side y
  rw [cos_add,rot x,rot y,rot z,closed,←hy,←hz,cx.1,cx.2,cy.1,cy.2,cz.1,law]
  rw [←hy] at sx
  rw [←hz] at sy
  have prod : |Lifted.det (inward m x) (outward m y)| * |Lifted.det (inward m y) (outward m z)| =
      Lifted.det (inward m x) (outward m y)*Lifted.det (inward m y) (outward m z) := by
    rw [←abs_mul,abs_of_nonneg]
    cases d
    · exact mul_nonneg (not_lt.mp (of_decide_eq_false sx)) (not_lt.mp (of_decide_eq_false sy))
    · exact mul_nonneg_of_nonpos_of_nonpos (of_decide_eq_true sx).le (of_decide_eq_true sy).le
  have q := mul_nonneg (abs_nonneg (Lifted.det (inward m x) (outward m y))) (abs_nonneg (Lifted.det (inward m y) (outward m z)))
  rw [prod] at q ⊢
  nlinarith [one_le_cosh (m.width y)]

theorem rotation_pos (d : Bool) (x : Arc) : 0 < m.rotation d x ∧ m.rotation d x ≤ π := by
  refine ⟨?_,((m.crossing x.1).bounds _ _).2⟩
  rw [Marks.rotation,Cross.turn,arccos_pos]
  set u := reverseDir (m.crossing x.1).enter (m.backwards x)
  set v := reverseDir (m.crossing x.1).leave (m.backwards (m.after d x))
  have hu : Lifted.unit u := by change Lifted.dot _ _ = 1; rw [reverse_dot]; exact (m.crossing x.1).first
  have hv : Lifted.unit v := by change Lifted.dot _ _ = 1; rw [reverse_dot]; exact (m.crossing x.1).second
  have ne : Lifted.det u v ≠ 0 := by
    have := (m.crossing x.1).nonparallel
    unfold Lifted.det at this ⊢
    intro e
    apply this
    revert e
    simp only [u,v]
    cases m.backwards x <;> cases m.backwards (m.after d x) <;> simp only [reverseDir,if_true,if_false,Bool.false_eq_true,Prod.fst_neg,Prod.snd_neg] <;> intro e <;> linarith
  have e : (Lifted.dot u v)^2+(Lifted.det u v)^2 = 1 := by
    have : (Lifted.dot u v)^2+(Lifted.det u v)^2 = Lifted.dot u u*Lifted.dot v v := by unfold Lifted.dot Lifted.det; ring
    rw [this,show Lifted.dot u u = 1 from hu,show Lifted.dot v v = 1 from hv,one_mul]
  have := sq_pos_of_ne_zero ne
  nlinarith

/-- Three turns with the pairwise inequalities make at least a full turn. -/
theorem full_turn {r s t : ℝ} (hr : 0 < r ∧ r ≤ π) (hs : 0 < s ∧ s ≤ π) (ht : 0 < t ∧ t ≤ π)
    (a : cos t ≤ cos (r+s)) (b : cos r ≤ cos (s+t)) : 2*π ≤ r+s+t := by
  by_contra! n
  have key {u v w : ℝ} (hu : 0 < u ∧ u ≤ π) (hv : 0 < v ∧ v ≤ π) (hw : 0 < w ∧ w ≤ π) (small : u+v+w < 2*π)
      (h : cos w ≤ cos (u+v)) : u+v ≤ w := by
    rcases le_total (u+v) π with q|q
    · by_contra! z
      exact absurd h (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi hw.1.le q z))
    · have e : cos (u+v) = cos (2*π-(u+v)) := (cos_two_pi_sub _).symm
      rw [e] at h
      exact absurd h (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi hw.1.le (by linarith) (by linarith)))
  have p := key hr hs ht n a
  have q := key hs ht hr (by linarith) b
  linarith [hs.1]

/-- A contractible triangle of arcs has angle sum at most `π`. -/
theorem triangle_turn (J : Frames a) (b : Bool) (one : a.element m (m.tri b) = 1) : 2*π ≤ m.rotations m.faceDir (m.tri b) := by
  have h := (trace_iff m.code m.faceDir b).mpr (sameHand _ _).symm
  have closed : m.after m.faceDir (m.after m.faceDir (m.after m.faceDir (0,b))) = (0,b) := by
    have c := of_decide_eq_true h
    simp only [A,List.map_cons,List.map_nil,List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.nil_append,List.cons.injEq] at c
    exact c.2.2.1
  set d := m.faceDir
  set x : Arc := (0,b)
  have first : a.element m [x,m.after d x,m.after d (m.after d x)] = 1 := one
  have second : a.element m [m.after d x,m.after d (m.after d x),m.after d (m.after d (m.after d x))] = 1 := by
    rw [closed]
    have e : a.sheets.step m x*(a.sheets.step m (m.after d x)*a.sheets.step m (m.after d (m.after d x))) = 1 := by
      simpa [Anchored.element,Sheets.word] using first
    have f : a.sheets.step m (m.after d x)*a.sheets.step m (m.after d (m.after d x))*a.sheets.step m x = 1 := by
      rw [eq_inv_of_mul_eq_one_right e,inv_mul_cancel]
    simpa [Anchored.element,Sheets.word,mul_assoc] using f
  have p := third_turn m J d x closed first
  have q := third_turn m J d (m.after d x) (by rw [closed]) second
  rw [closed] at q
  have := full_turn (rotation_pos m d x) (rotation_pos m d (m.after d x)) (rotation_pos m d (m.after d (m.after d x))) p q
  change _ ≤ m.rotation d x+(m.rotation d (m.after d x)+(m.rotation d (m.after d (m.after d x))+0))
  linarith

/-- The angles of a contractible triangle. -/
theorem triangle_fan (J : Frames a) (b : Bool) (one : a.element m (m.tri b) = 1) : Nonempty (Fan 3 (m.rotations m.faceDir (m.tri b))) := by
  have t := triangle_turn m J b one
  refine ⟨⟨fun _ => 3*π-m.rotations m.faceDir (m.tri b),fun _ => show 3*π-m.rotations m.faceDir (m.tri b) ≤ π by linarith,?_⟩⟩
  simp

#print axioms triangle_fan
end
end Klein.Pants.Weave.Paving
