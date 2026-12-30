import DGeometry

/-! # The glued model over a quotient of the hyperbolic plane
Let `c` be a map from the hyperbolic plane to a set, for instance the projection to a
quotient by a group. A `Fit` places every cuff of the glued surface in the plane so that
the hexagons agree with the placement of each of their three cuffs, and `c` does not see a
seam, a full turn along a cuff, or a gluing with its twist. Then there is a map from the glued
surface which, in the chart around every point, is `c`. -/
namespace Klein.Hexagonal
open Set Metric UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {p : Marking} {T : Type}

/-- In a chart around `z` the map `f` is `c`. -/
def Follows (c : UnitVector → T) (f : Glued p → T) (z : Glued p) : Prop :=
  ∃ (o : UnitVector) (r : ℝ) (_ : 0 < r) (e : ↥(ball z r) ≃ᵢ ↥(ball o r)),
    (∀ h : z ∈ ball z r, (e ⟨z,h⟩).val = o) ∧ ∀ w, f w.val = c (e w).val

theorem ball_follow {c : UnitVector → T} {f : Glued p → T} {X : Type} {a : X → Glued p} {d : X → UnitVector}
    {u : X} {R : ℝ} (hr : 0 < R) (S : X → Prop) (hu : S u)
    (left : ∀ y ∈ ball (a u) R, ∃ v, S v ∧ a v = y)
    (right : ∀ p ∈ ball (d u) R, ∃ v, S v ∧ d v = p)
    (eq : ∀ v w, S v → S w → dist (a v) (a w) = dist (d v) (d w))
    (follow : ∀ v, S v → f (a v) = c (d v)) : Follows c f (a u) := by
  choose g hg eg using left
  let h : ↥(ball (a u) R) → ↥(ball (d u) R) := fun y => ⟨d (g y.val y.property),by
      rw [mem_ball,← eq _ _ (hg _ _) hu,eg]
      exact y.property⟩
  have iso : Isometry h := by
    apply Isometry.of_dist_eq
    intro y z
    change dist (d (g y.val y.property)) (d (g z.val z.property)) = dist y.val z.val
    rw [← eq _ _ (hg _ _) (hg _ _),eg,eg]
  have cancel (y : ↥(ball (a u) R)) (v) (hv : S v) (e : a v = y.val) : (h y).val = d v := by
    apply dist_eq_zero.mp
    change dist (d (g y.val y.property)) (d v) = 0
    rw [← eq _ _ (hg _ _) hv,eg,e,dist_self]
  have onto : Function.Surjective h := by
    rintro ⟨p,hp⟩
    obtain ⟨v,hv,rfl⟩ := right p hp
    have k : a v ∈ ball (a u) R := by
      rw [mem_ball,eq _ _ hv hu]
      exact hp
    exact ⟨⟨a v,k⟩,Subtype.ext (cancel _ _ hv rfl)⟩
  refine ⟨d u,R,hr,⟨Equiv.ofBijective h ⟨iso.injective,onto⟩,iso⟩,fun k => cancel ⟨a u,k⟩ u hu rfl,fun w => ?_⟩
  change f w.val = c (d (g w.val w.property))
  rw [←follow _ (hg _ _),eg]

theorem Patch.follow (P : Patch p) {c : UnitVector → T} {f : Glued p → T} (A : UnitVector ≃ᵢ UnitVector)
    (fill : ∀ q ∈ ball (P.dev P.base) P.r, ∃ x, P.active (sheet x) ∧ P.dev x = q)
    (upper : ∀ x y, P.near x → P.near y → (net p).gap x y ≤ dist (P.dev x) (P.dev y))
    (k : ∀ x, P.active (sheet x) → f ((net p).point x) = c (A (P.dev x))) :
    Follows c f ((net p).point P.base) := by
  refine ball_follow (a:=(net p).point) (d:=fun x => A (P.dev x)) P.pos P.near P.here ?_ ?_
    (fun x y hx hy => (le_antisymm (upper x y hx hy) (P.no_shortcut hx hy)).trans (A.dist_eq _ _).symm)
    (fun x hx => k x hx.1)
  · intro z
    refine Quotient.inductionOn z ?_
    intro x h
    rw [mem_ball,dist_comm] at h
    exact ⟨x,P.small h,rfl⟩
  · intro q hq
    have hq' : A.symm q ∈ ball (P.dev P.base) P.r := by
      rw [mem_ball,←A.dist_eq,A.apply_symm_apply]; exact hq
    obtain ⟨x,hx,e⟩ := fill _ hq'
    exact ⟨x,⟨hx,by rw [e]; exact hq'⟩,by change A (P.dev x) = q; rw [e,A.apply_symm_apply]⟩

/-- The coordinates of the hexagon `v` along its cuff `j`. -/
def frame (p : Marking) (v : Fin 4) (j : Fin 3) : UnitVector ≃ᵢ UnitVector :=
  cuffFrame (width p (edgeAt v 0)) (width p (edgeAt v 1)) (width p (edgeAt v 2)) j

structure Fit (p : Marking) {T : Type} (c : UnitVector → T) where
  pose : Fin 4 → Bool → Fin 3 → UnitVector ≃ᵢ UnitVector
  same : ∀ v b j k q, pose v b j (orientX b (frame p v j q)) = pose v b k (orientX b (frame p v k q))
  side : ∀ v j q, c (pose v true j q) = c (pose v false j q)
  turn : ∀ v b j q, c (pose v b j (shiftEast (2*width p (edgeAt v j)) q)) = c (pose v b j q)
  glue : ∀ i q, c (pose (target i).1 true (target i).2 q) =
    c (pose (origin i).1 true (origin i).2 (shiftEast (shift p i) (collarTurn false q)))

namespace Fit
variable {c : UnitVector → T} (F : Fit p c)

/-- The placement of a hexagon. -/
def put (v : Fin 4) (b : Bool) (q : UnitVector) : UnitVector := F.pose v b 0 (orientX b (frame p v 0 q))
theorem put_eq (v b j q) : F.put v b q = F.pose v b j (orientX b (frame p v j q)) := F.same _ _ _ _ _
def value (x : Raw) : T := c (F.put x.1 x.2.1 (view p x))

theorem port_eq (v b j) (x : Hull) : F.value (v,b,x) = c (F.pose v true j (orientX b (frame p v j (develop (corners (width p) v) x)))) := by
  change c (F.put v b _) = _
  rw [F.put_eq v b j]
  cases b
  · exact (F.side _ _ _).symm
  · rfl

theorem east_add (s t : ℝ) (q : UnitVector) : shiftEast s (shiftEast t q) = shiftEast (s+t) q := by
  apply equal_xy
  · change Real.sinh s*(Real.cosh t*q.time+Real.sinh t*q.x)+Real.cosh s*(Real.sinh t*q.time+Real.cosh t*q.x) = Real.sinh (s+t)*q.time+Real.cosh (s+t)*q.x
    rw [Real.sinh_add,Real.cosh_add]; ring
  · rfl

theorem turns (v b j) (n : ℤ) : ∀ q, c (F.pose v b j (shiftEast (n*(2*width p (edgeAt v j))) q)) = c (F.pose v b j q) := by
  have up (n : ℤ) (h : ∀ q, c (F.pose v b j (shiftEast (n*(2*width p (edgeAt v j))) q)) = c (F.pose v b j q)) (q) :
      c (F.pose v b j (shiftEast ((n+1:ℤ)*(2*width p (edgeAt v j))) q)) = c (F.pose v b j q) := by
    have := F.turn v b j (shiftEast (n*(2*width p (edgeAt v j))) q)
    rw [h,east_add] at this
    have e : 2*width p (edgeAt v j)+(n:ℝ)*(2*width p (edgeAt v j)) = ((n+1:ℤ):ℝ)*(2*width p (edgeAt v j)) := by push_cast; ring
    rw [←this,e]
  have down (n : ℤ) (h : ∀ q, c (F.pose v b j (shiftEast (n*(2*width p (edgeAt v j))) q)) = c (F.pose v b j q)) (q) :
      c (F.pose v b j (shiftEast ((n-1:ℤ)*(2*width p (edgeAt v j))) q)) = c (F.pose v b j q) := by
    have := F.turn v b j (shiftEast ((n-1:ℤ)*(2*width p (edgeAt v j))) q)
    rw [←this,east_add,←h q]
    have e : 2*width p (edgeAt v j)+((n-1:ℤ):ℝ)*(2*width p (edgeAt v j)) = n*(2*width p (edgeAt v j)) := by push_cast; ring
    rw [e]
  induction n using Int.induction_on with
  | hz => intro q; congr 2; apply equal_xy <;> simp [shiftEast,east]
  | hp i ih => exact up _ ih
  | hn i ih => exact down _ ih

theorem shift_mod {v b j} {s t : ℝ} (h : ∃ n : ℤ, s = t+n*(2*width p (edgeAt v j))) (q) :
    c (F.pose v b j (shiftEast s q)) = c (F.pose v b j (shiftEast t q)) := by
  obtain ⟨n,rfl⟩ := h
  rw [←F.turns v b j n (shiftEast t q),east_add,add_comm]

theorem turn_east (e : Bool) (s : ℝ) (q : UnitVector) : collarTurn e (shiftEast s q) = shiftEast (signed e s) (collarTurn e q) := by
  cases e
  · apply equal_xy <;> simp [collarTurn,flipX,exchangeAxes,reflectAxis,shiftEast,east,swap,signed]
    try ring
  · rfl
theorem orient_east (e : Bool) (s : ℝ) (q : UnitVector) : orientX e (shiftEast s q) = shiftEast (signed e s) (orientX e q) := by
  cases e
  · exact mirror_east s q
  · rfl

theorem glue_mod {i : Fin 6} {s t : ℝ} (h : ∃ n : ℤ, s+t = shift p i+n*(2*width p i)) (q) :
    c (F.pose (target i).1 true (target i).2 (shiftEast t q)) =
      c (F.pose (origin i).1 true (origin i).2 (shiftEast s (collarTurn false q))) := by
  rw [F.glue,turn_east,east_add]
  apply F.shift_mod
  obtain ⟨n,h⟩ := h
  refine ⟨-n,?_⟩
  rw [(ports i).1]
  simp only [signed]; push_cast; simp; linarith

theorem frame_rim (v j) {t : ℝ} (ht : t ∈ Icc 0 (width p (edgeAt v j))) :
    frame p v j (develop (corners (width p) v) (rim j (width p (edgeAt v j)) t)) = east t base := by
  have e : ![width p (edgeAt v 0),width p (edgeAt v 1),width p (edgeAt v 2)] j = width p (edgeAt v j) := by fin_cases j <;> rfl
  have := cuff_frame_rim (width_pos p (edgeAt v 0)) (width_pos p (edgeAt v 1)) (width_pos p (edgeAt v 2)) j t (by rwa [e])
  rw [e] at this; exact this

theorem value_seam (v b j t) : F.value (v,b,seamPoint j t) = F.value (v,!b,seamPoint j t) := by
  rw [F.port_eq v b (j+1),F.port_eq v (!b) (j+1)]
  have x : (frame p v (j+1) (develop (corners (width p) v) (seamPoint j t))).x = 0 := by
    refine (cuff_frame_x (width_pos p _) (width_pos p _) (width_pos p _) (j+1) _).trans ?_
    refine (support_develop_zero (width_pos p _) (width_pos p _) (width_pos p _) _ _).mpr ?_
    have : 2*((j+1 : Fin 3).val : Fin 6)-1 = 2*(j.val : Fin 6)+1 := by revert j; decide
    rw [this]; exact seamPoint_liesOn j t
  have k (b : Bool) : orientX b (frame p v (j+1) (develop (corners (width p) v) (seamPoint j t))) =
      frame p v (j+1) (develop (corners (width p) v) (seamPoint j t)) := by
    cases b
    · apply equal_xy
      · change -(frame p v (j+1) _).x = _; rw [x,neg_zero]
      · rfl
    · rfl
  rw [k,k]

theorem value_stitch (i b d s t) (h : matchAt (width p i) (shift p i) b d s t) :
    F.value (bank (origin i) b (width p i) s) = F.value (bank (target i) d (width p i) t) := by
  obtain ⟨hs,ht,n,e⟩ := h
  have o := (ports i).1
  have o' := (ports i).2
  rw [bank,bank,F.port_eq _ b (origin i).2,F.port_eq _ d (target i).2]
  have a := frame_rim (p:=p) (origin i).1 (origin i).2 (t:=s) (by rwa [o])
  have a' := frame_rim (p:=p) (target i).1 (target i).2 (t:=t) (by rwa [o'])
  rw [o] at a; rw [o'] at a'
  rw [a,a',orientX_axis,orientX_axis]
  have := F.glue_mod (i:=i) (s:=signed b s) (t:=signed d t) ⟨n,e⟩ base
  rw [turn_base] at this
  exact this.symm

theorem value_free {x y : Raw} {r : ℝ} (h : Chain (net p).leg x y r) (hr : r = 0) : F.value x = F.value y := by
  induction h with
  | stay => rfl
  | back _ ih => exact (ih hr).symm
  | join h k ih ik =>
    have a := (net p).bounded _ _ h
    have b := (net p).bounded _ _ k
    exact (ih (by linarith only [hr,a,b])).trans (ik (by linarith only [hr,a,b]))
  | one l =>
    change Leg (width p) (shift p) _ _ _ at l
    cases l with
    | inside v b x y =>
      rw [chord_dist] at hr
      have := dist_eq_zero.mp hr
      change c (F.put v b (develop _ x)) = c (F.put v b (develop _ y))
      rw [this]
    | seam v b j t => exact F.value_seam v b j t
    | stitch i b c s t h => exact F.value_stitch i b c s t h

/-- The map from the glued surface. -/
def fold (z : Glued p) : T := F.value (Quotient.out z)
theorem fold_point (x : Raw) : F.fold ((net p).point x) = F.value x :=
  F.value_free (point_iff_free.mp (Quotient.out_eq ((net p).point x))) rfl

#print axioms fold_point
end Fit
end
end Klein.Hexagonal
