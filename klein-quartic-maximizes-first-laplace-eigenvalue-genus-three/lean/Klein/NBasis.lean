import NHandle
import NLines
import NMatch

/-! # Marked pairs of a one-holed torus
Two elements that generate the group of a one-holed torus are represented by simple
closed geodesics that cross once, and their commutator is represented by the boundary.
From these classical facts the pairs of matrices used in the length estimate for the
boundary are constructed. -/
namespace Klein.Fuchs
open Primitive Primitive.Lifted Set
open Spline.Deck.Patches.Window
open Spline.Deck.Patches.Window.SpinLift Spline.Deck.Patches.Window.Handle
open Klein.Order (boostLin boostLin_lorentz)
open scoped Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 34000

local infixl:70 " ⬝ " => Spline.Axis.mul

/-! ### Matrices -/

def asMatrix (A : Short.Lift) : M2 := ⟨A.a,A.b,A.c,A.d⟩

theorem asMatrix_mul (A B : Short.Lift) : asMatrix (A.mul B) = asMatrix A ⬝ asMatrix B := rfl
theorem asMatrix_inv (A : Short.Lift) : asMatrix A.inv = adj (asMatrix A) := rfl

theorem Covers.inv {A : M2} {L : Lin} (h : Covers A L) : Covers (adj A) L.symm := by
  refine ⟨by rw [det_adj]; exact h.1,fun p => ?_⟩
  have k := h.2 (L.symm p)
  rw [L.apply_symm_apply] at k
  rw [k,←comp_move,inv_mul h.1,move_eye]

theorem Covers.neg {A : M2} {L : Space → Space} (h : Covers A L) : Covers (opp A) L := by
  refine ⟨?_,fun p => ?_⟩
  · rw [←h.1]; simp only [Spline.Deck.Patches.Window.SpinLift.determinant,opp]; ring
  · rw [h.2]
    apply matrix_ext <;> simp only [move,opp,tp,Spline.Axis.mul] <;> ring

/-- A matrix with positive trace that translates a line is conjugate to a boost. -/
theorem conjugate {A F : M2} {L P : Lin} (hA : Covers A L) (hF : Covers F P) {d : V} (hd : Lifted.unit d) {r : ℝ}
    (law : ∀ s, L (P (ray s d)) = P (ray (s+r) d)) :
    signedEq (A ⬝ F) (F ⬝ spin d (r/2)) := by
  refine axis_lift hA.1 hF.1 hd fun s => ?_
  rw [←hF.2,←hF.2,←hA.2,law]

/-- The trace of a matrix conjugate to a boost. -/
theorem half_of {A : Short.Lift} {F : M2} (hF : determinant F = 1) {d : V} {r : ℝ} (e : signedEq (asMatrix A ⬝ F) (F ⬝ spin d r)) :
    (A.half = Real.cosh r ∧ asMatrix A ⬝ F = F ⬝ spin d r) ∨ (A.half = -Real.cosh r ∧ asMatrix A ⬝ F = opp (F ⬝ spin d r)) := by
  have t (X : M2) (h : asMatrix A ⬝ F = X) : A.half = (Spline.Axis.tr (X ⬝ adj F))/2 := by
    have : asMatrix A = X ⬝ adj F := by rw [←h,assoc,mul_inv hF,Spline.Deck.Patches.Window.SpinLift.right]
    rw [←this]; rfl
  have c : Spline.Axis.tr ((F ⬝ spin d r) ⬝ adj F) = 2*Real.cosh r := by
    rw [trace_cyclic,←assoc,inv_mul hF,left]
    simp only [Spline.Axis.tr,spin,Spline.Axis.boost]; ring
  rcases e with e|e
  · left; refine ⟨?_,e⟩; rw [t _ e,c]; ring
  · right; refine ⟨?_,e⟩
    rw [t _ e,neg_left]
    have : Spline.Axis.tr (opp ((F ⬝ spin d r) ⬝ adj F)) = -Spline.Axis.tr ((F ⬝ spin d r) ⬝ adj F) := by
      simp only [Spline.Axis.tr,opp]; ring
    rw [this,c]; ring

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

/-- A conjugate of a closed geodesic, or of its inverse, translates its lift. -/
theorem conj_law (i : ℕ) {e : ℤ} (b : S.Δ) (s r : ℝ) :
    (b*G.axis i^e*b⁻¹ : S.Δ).val (((boostLin s).trans (G.pose i)).trans b.val (ray r (1,0))) =
      ((boostLin s).trans (G.pose i)).trans b.val (ray (r+e*l i) (1,0)) := by
  change b.val ((G.axis i^e : S.Δ).val (b.val.symm (b.val (G.pose i (boost s _))))) = b.val (G.pose i (boost s _))
  rw [ContinuousLinearEquiv.symm_apply_apply,G.shift_pow,boost_ray,boost_ray,boost_ray]
  congr 3; ring

theorem pose_place (i : ℕ) (b : S.Δ) (s r : ℝ) :
    ((boostLin s).trans (G.pose i)).trans b.val (ray r (1,0)) = (b • G.lift i (s+r)).val := by
  change b.val (G.pose i (boost s _)) = b.val (G.pose i (ray _ _))
  rw [boost_ray]

theorem pose_lorentz (i : ℕ) (b : S.Δ) (s : ℝ) : Lorentz (((boostLin s).trans (G.pose i)).trans b.val) :=
  ((boostLin_lorentz s).trans (G.posed i)).trans (S.lorentz _ b.property)

/-- The half trace of a matrix over a closed geodesic. -/
theorem half_closed {A : Short.Lift} {i : ℕ} {e : ℤ} (he : Mark.Sign e) {b : S.Δ}
    (h : Covers (asMatrix A) (b*G.axis i^e*b⁻¹ : S.Δ).val) : A.half = Real.cosh (l i/2) ∨ A.half = -Real.cosh (l i/2) := by
  obtain ⟨F,hF⟩ := (pose_lorentz (G := G) i b 0).covered
  have k := half_of hF.1 (conjugate h hF (d := (1,0)) (by norm_num [Lifted.unit,Lifted.dot]) (conj_law i b 0))
  have c : Real.cosh (e*l i/2) = Real.cosh (l i/2) := by
    rcases he with rfl|rfl
    · simp
    · rw [show (((-1:ℤ):ℝ)*l i/2) = -(l i/2) by push_cast; ring,Real.cosh_neg]
  rw [c] at k
  exact k.imp And.left And.left

/-! ### The classical facts -/

/-- Classical facts on a one-holed torus `U` with boundary the geodesic `k`. Its group is
free of rank two. Two elements form a basis exactly if they are represented by simple
closed geodesics that cross once, and then their commutator is represented by the
boundary. -/
structure TorusBasis (G : Geodesics S l) (sheet : Set Sky) (k : ℕ) : Prop where
  free : Nonempty (F2 ≃* MulAction.stabilizer S.Δ sheet)
  basis : ∀ γ δ : MulAction.stabilizer S.Δ sheet, generate γ δ → ∃ i j, i ≠ j ∧ ∃ (b c : S.Δ) (d e : ℤ), Mark.Sign d ∧ Mark.Sign e ∧
    γ.val = b*G.axis i^d*b⁻¹ ∧ δ.val = c*G.axis j^e*c⁻¹ ∧ ∃ s t, b • G.lift i s = c • G.lift j t
  boundary : ∀ γ δ : MulAction.stabilizer S.Δ sheet, generate γ δ → ∃ (b : S.Δ) (e : ℤ), Mark.Sign e ∧
    (γ*δ*γ⁻¹*δ⁻¹).val = b*G.axis k^e*b⁻¹

/-- Two crossing closed geodesics in one frame. -/
theorem crossing_frame {i j : ℕ} (ne : i ≠ j) {b c : S.Δ} {s t : ℝ} (p : b • G.lift i s = c • G.lift j t) :
    ∃ (P : Lin) (d : V), Lorentz P ∧ Lifted.unit d ∧ d.2 ≠ 0 ∧
      (∀ e : ℤ, ∀ r, (b*G.axis i^e*b⁻¹ : S.Δ).val (P (ray r (1,0))) = P (ray (r+e*l i) (1,0))) ∧
      ∀ e : ℤ, ∀ r, (c*G.axis j^e*c⁻¹ : S.Δ).val (P (ray r d)) = P (ray (r+e*l j) d) := by
  let P := ((boostLin s).trans (G.pose i)).trans b.val
  let Q := ((boostLin t).trans (G.pose j)).trans c.val
  have hP : Lorentz P := pose_lorentz i b s
  have hQ : Lorentz Q := pose_lorentz j c t
  have pb : P Lifted.base = Q Lifted.base := by
    have z : (Lifted.base : Space) = ray 0 (1,0) := by simp [ray,Lifted.base]
    have a := pose_place (G := G) i b s 0
    have a' := pose_place (G := G) j c t 0
    rw [add_zero,←z] at a a'
    exact a.trans ((congrArg Subtype.val p).trans a'.symm)
  let R : Lin := Q.trans P.symm
  have hR : Lorentz R := hQ.trans hP.symm
  have PR (x : Space) : P (R x) = Q x := P.apply_symm_apply _
  have rb : R Lifted.base = Lifted.base := by apply P.injective; rw [PR,pb]
  let f : Space := (0,1,0)
  have f0 : (R f).1 = 0 := by
    have := hR.inner f Lifted.base; rw [rb] at this
    simpa [f,lor,Lifted.dot,Lifted.base] using this
  let d : V := (R f).2
  have hd : Lifted.unit d := by
    have := hR.inner f f
    simp only [lor,Lifted.dot,f0] at this
    change d.1*d.1+d.2*d.2 = 1
    simp only [f] at this; simp only [d]; linarith
  have rr (r : ℝ) : P (ray r d) = Q (ray r (1,0)) := by
    rw [←PR]
    congr 1
    have a : ray r (1,0) = Real.cosh r • Lifted.base+Real.sinh r • f := by ext <;> simp [ray,Lifted.base,f]
    have a' : ray r d = Real.cosh r • Lifted.base+Real.sinh r • R f := by
      ext <;> simp [ray,Lifted.base,f0,d]
    rw [a,a',map_add,map_smul,map_smul,rb]
  refine ⟨P,d,hP,hd,fun z => ?_,fun e r => conj_law i b s r,fun e r => ?_⟩
  · -- otherwise the two lines would agree
    have sq : d.1*d.1 = 1 := by have : d.1*d.1+d.2*d.2 = 1 := hd; rw [z] at this; linarith
    have on : ∃ u, (c⁻¹*b) • G.lift i (s+1) = G.lift j u := by
      refine ⟨t+d.1,?_⟩
      rw [mul_smul,inv_smul_eq_iff]
      apply Subtype.ext
      rw [←pose_place,←pose_place]
      change P _ = Q _
      rw [←rr]
      congr 1
      have : d.1 = 1 ∨ d.1 = -1 := by
        have : (d.1-1)*(d.1+1) = 0 := by linear_combination sq
        rcases mul_eq_zero.mp this with z|z
        · left; linarith
        · right; linarith
      rcases this with q|q <;> ext <;> simp [ray,q,z]
    obtain ⟨u,hu⟩ := on
    have start : (c⁻¹*b) • G.lift i s = G.lift j t := by rw [mul_smul,p,inv_smul_smul]
    have h := height_line i j (c⁻¹*b) start (s+1)
    rw [hu,←spot_zero,height_spot] at h
    have path : G.path i s = G.path j t := (S.cls_eq.mpr ⟨c⁻¹*b,rfl⟩).trans (congrArg S.cls start)
    have tr := G.transverse i j ne s t path
    have sh : Real.sinh (s+1-s) ≠ 0 := by rw [add_sub_cancel_left]; exact (Real.sinh_pos_iff.mpr one_pos).ne'
    exact mul_ne_zero (neg_ne_zero.mpr tr) sh h.symm
  · rw [rr,rr]; exact conj_law j c t r

/-- The marked pairs. -/
def MarkedPair (sheet : Set Sky) (A B : Short.Lift) : Prop :=
  ∃ γ δ : MulAction.stabilizer S.Δ sheet, generate γ δ ∧ Covers (asMatrix A) γ.val.val ∧ Covers (asMatrix B) δ.val.val ∧
    0 < A.half ∧ 0 < B.half

variable {sheet : Set Sky} {k : ℕ}

/-- A marked pair in a common frame. -/
theorem TorusBasis.normal (T : TorusBasis G sheet k) {A B : Short.Lift} (h : MarkedPair (S := S) sheet A B) :
    ∃ (F : M2) (d : V) (p q : ℝ) (i : ℕ), determinant F = 1 ∧ Lifted.unit d ∧ d.2 ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ Real.cosh p = Real.cosh (l i/2) ∧
      A.half = Real.cosh p ∧ B.half = Real.cosh q ∧ asMatrix A ⬝ F = F ⬝ spin (1,0) p ∧ asMatrix B ⬝ F = F ⬝ spin d q := by
  obtain ⟨γ,δ,g,hA,hB,pA,pB⟩ := h
  obtain ⟨i,j,ne,b,c,u,v,hu,hv,eγ,eδ,s,t,x⟩ := T.basis γ δ g
  obtain ⟨P,d,hP,hd,d2,lawA,lawB⟩ := crossing_frame ne x
  obtain ⟨F,hF⟩ := hP.covered
  rw [eγ] at hA
  rw [eδ] at hB
  have kA := half_of hF.1 (conjugate hA hF (d := (1,0)) (by norm_num [Lifted.unit,Lifted.dot]) (lawA u))
  have kB := half_of hF.1 (conjugate hB hF hd (lawB v))
  have li := G.positive i
  have lj := G.positive j
  have nz {e : ℤ} (he : Mark.Sign e) {r : ℝ} (hr : 0 < r) : (e:ℝ)*r/2 ≠ 0 := by
    rcases he with rfl|rfl <;> push_cast <;> [exact (by positivity : (0:ℝ) < 1*r/2).ne';exact (by linarith : (-1:ℝ)*r/2 < 0).ne]
  have co : Real.cosh (u*l i/2) = Real.cosh (l i/2) := by
    rcases hu with rfl|rfl
    · simp
    · rw [show (((-1:ℤ):ℝ)*l i/2) = -(l i/2) by push_cast; ring,Real.cosh_neg]
  have fA := kA.resolve_right fun z => by have := Real.cosh_pos (u*l i/2); linarith [z.1]
  have fB := kB.resolve_right fun z => by have := Real.cosh_pos (v*l j/2); linarith [z.1]
  exact ⟨F,d,_,_,i,hF.1,hd,d2,nz hu li,nz hv lj,co,fA.1,fB.1,fA.2,fB.2⟩

/-- The half trace of a product in the common frame. -/
theorem half_product {A B : Short.Lift} {F : M2} (hF : determinant F = 1) {X Y : M2}
    (a : asMatrix A ⬝ F = F ⬝ X) (b : asMatrix B ⬝ F = F ⬝ Y) : (A.mul B).half = Spline.Axis.tr (X ⬝ Y)/2 := by
  have e : asMatrix (A.mul B) ⬝ F = F ⬝ (X ⬝ Y) := by rw [asMatrix_mul,assoc,b,←assoc,a,assoc]
  have : asMatrix (A.mul B) = (F ⬝ (X ⬝ Y)) ⬝ adj F := by rw [←e,assoc,mul_inv hF,Spline.Deck.Patches.Window.SpinLift.right]
  change Spline.Axis.tr (asMatrix (A.mul B))/2 = _
  rw [this,trace_cyclic,←assoc,inv_mul hF,left]

theorem product_trace {d : V} (p q : ℝ) :
    Spline.Axis.tr (spin (1,0) p ⬝ spin d q)/2 = Real.cosh p*Real.cosh q+d.1*(Real.sinh p*Real.sinh q) := by
  simp only [Spline.Axis.tr,Spline.Axis.mul,spin,Spline.Axis.boost]; ring

theorem TorusBasis.crosses (T : TorusBasis G sheet k) {A B : Short.Lift} (h : MarkedPair (S := S) sheet A B) :
    A.crosses B ∧ 0 < (A.mul B).half := by
  obtain ⟨F,d,p,q,i,hF,hd,d2,hp,hq,_,ha,hb,eA,eB⟩ := T.normal h
  have ab := (half_product hF eA eB).trans (product_trace p q)
  have hd' : d.1*d.1+d.2*d.2 = 1 := hd
  have sp : Real.sinh p ≠ 0 := Real.sinh_ne_zero.mpr hp
  have sq : Real.sinh q ≠ 0 := Real.sinh_ne_zero.mpr hq
  constructor
  · let X : Short.Lift := ⟨Real.cosh p+Real.sinh p,0,0,Real.cosh p-Real.sinh p,by linear_combination Real.cosh_sq_sub_sinh_sq p⟩
    let Y : Short.Lift := ⟨Real.cosh q+d.1*Real.sinh q,d.2*Real.sinh q,d.2*Real.sinh q,Real.cosh q-d.1*Real.sinh q,by
      linear_combination Real.cosh_sq_sub_sinh_sq q-Real.sinh q^2*hd'⟩
    refine ⟨X,Y,rfl,rfl,fun e => sp ?_,?_,?_⟩
    · have e' : Real.cosh p+Real.sinh p = Real.cosh p-Real.sinh p := e
      linarith
    · have := mul_ne_zero d2 sq
      exact mul_self_pos.mpr this
    · have xa : X.half = Real.cosh p := by simp only [Short.Lift.half,X]; ring
      have ya : Y.half = Real.cosh q := by simp only [Short.Lift.half,Y]; ring
      have xy : (X.mul Y).half = Real.cosh p*Real.cosh q+d.1*(Real.sinh p*Real.sinh q) := by
        simp only [Short.Lift.half,Short.Lift.mul,X,Y]; ring
      have f1 := A.fricke B
      have f2 := X.fricke Y
      rw [ha,hb,ab] at f1
      rw [xa,ya,xy] at f2
      linarith
  · rw [ab]
    have d1 : |d.1| ≤ 1 := by rw [←sq_le_one_iff_abs_le_one]; nlinarith [mul_self_nonneg d.2]
    have a1 : |Real.sinh p| < Real.cosh p := by
      rw [Real.abs_sinh,←Real.cosh_abs p]; exact Real.sinh_lt_cosh _
    have a2 : |Real.sinh q| < Real.cosh q := by
      rw [Real.abs_sinh,←Real.cosh_abs q]; exact Real.sinh_lt_cosh _
    have m : |d.1*(Real.sinh p*Real.sinh q)| ≤ |Real.sinh p| * |Real.sinh q| := by
      rw [abs_mul,abs_mul]
      exact mul_le_of_le_one_left (by positivity) d1
    have m2 : |Real.sinh p| * |Real.sinh q| < Real.cosh p*Real.cosh q :=
      mul_lt_mul'' a1 a2 (abs_nonneg _) (abs_nonneg _)
    linarith [neg_abs_le (d.1*(Real.sinh p*Real.sinh q))]

/-- A lift with positive trace. -/
theorem positive_lift {γ : S.Δ} {i : ℕ} {e : ℤ} (he : Mark.Sign e) {b : S.Δ} (h : γ = b*G.axis i^e*b⁻¹) :
    ∃ A : Short.Lift, Covers (asMatrix A) γ.val ∧ 0 < A.half := by
  obtain ⟨M,hM⟩ := (S.lorentz _ γ.property).covered
  let A : Short.Lift := ⟨M.a,M.b,M.c,M.d,hM.1⟩
  have c := Real.cosh_pos (l i/2)
  have hA : Covers (asMatrix A) γ.val := hM
  rcases half_closed he (h ▸ hA) with z|z
  · exact ⟨A,hA,z ▸ c⟩
  · refine ⟨⟨-A.a,-A.b,-A.c,-A.d,by linear_combination A.det⟩,hA.neg,?_⟩
    have : (-A.a+-A.d)/2 = -A.half := by simp only [Short.Lift.half]; ring
    change 0 < (-A.a+-A.d)/2
    rw [this,z,neg_neg]; exact c

/-- The marked pairs of matrices of a one-holed torus. -/
def TorusBasis.pairs (T : TorusBasis G sheet k) : Short.PrimitivePairs l (l k) where
  marked := MarkedPair (S := S) sheet
  start := by
    obtain ⟨f⟩ := T.free
    have g := generate_map free_generate f
    obtain ⟨i,j,_,b,c,u,v,hu,hv,eγ,eδ,_⟩ := T.basis _ _ g
    obtain ⟨A,hA,pA⟩ := positive_lift hu eγ
    obtain ⟨B,hB,pB⟩ := positive_lift hv eδ
    exact ⟨A,B,_,_,g,hA,hB,pA,pB⟩
  simple A B h := by
    obtain ⟨F,d,p,q,i,_,_,_,_,_,c,ha,_⟩ := T.normal h
    exact ⟨i,c.symm.trans ha.symm⟩
  crossed A B h := (T.crosses h).1
  boundary A B h := by
    obtain ⟨γ,δ,g,hA,hB,_,_⟩ := h
    obtain ⟨b,e,he,x⟩ := T.boundary γ δ g
    have c : Covers (asMatrix (A.boundary B)) (γ*δ*γ⁻¹*δ⁻¹).val.val := ((hA.comp hB).comp hA.inv).comp hB.inv
    rw [x] at c
    rcases half_closed he c with z|z
    · rw [z,abs_of_pos (Real.cosh_pos _)]
    · rw [z,abs_neg,abs_of_pos (Real.cosh_pos _)]
  swap A B h := by
    obtain ⟨γ,δ,g,hA,hB,a,b⟩ := h
    exact ⟨δ,γ,fun P e m i x y => g P e m i y x,hB,hA,b,a⟩
  rotate A B h := by
    have pos := (T.crosses h).2
    obtain ⟨γ,δ,g,hA,hB,a,b⟩ := h
    refine ⟨δ,(γ*δ)⁻¹,fun P e m i x y => g P e m i ?_ x,hB,(hA.comp hB).inv (L := (γ*δ).val.val),b,?_⟩
    · have := m _ _ (i _ y) (i _ x)
      rwa [inv_inv,mul_inv_cancel_right] at this
    · have : (A.mul B).inv.half = (A.mul B).half := by simp only [Short.Lift.half,Short.Lift.inv]; ring
      rw [this]; exact pos
  reverse A B h := by
    obtain ⟨γ,δ,g,hA,hB,a,b⟩ := h
    refine ⟨γ,δ⁻¹,fun P e m i x y => g P e m i x ?_,hA,hB.inv,a,?_⟩
    · have := i _ y; rwa [inv_inv] at this
    · have : B.inv.half = B.half := by simp only [Short.Lift.half,Short.Lift.inv]; ring
      rw [this]; exact b

#print axioms TorusBasis.pairs
end
end Klein.Fuchs
