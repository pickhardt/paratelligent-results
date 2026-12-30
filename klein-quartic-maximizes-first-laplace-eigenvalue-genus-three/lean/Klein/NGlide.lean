import NPlane

/-! # The axis of the glide
The product of the three walls is a glide of order eight. Its axis carries a
closed geodesic of minimal length, moved by an eighth of its length by the
glide and reversed by the first wall. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

/-- The number t and the radius of the arithmetic model. -/
def tau : ℝ := Hurwitz.t Hurwitz.eta
def rad : ℝ := √(tau^2-3)/2

theorem rad_sq : 4*rad^2 = tau^2-3 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr Hurwitz.split_place)
  rw [rad,div_pow]
  change √(tau^2-3)^2 = _ at h
  rw [h]; unfold tau; ring

theorem tau_sq : tau^2 = 2+Hurwitz.eta := by
  have r := Hurwitz.eta_spec.1
  unfold cubic at r
  unfold tau Hurwitz.t
  linear_combination (Hurwitz.eta+1)*r

def wall0 : SL(2,ℝ) := ⟨!![tau/2,1/2+rad;-(1/2-rad),tau/2],by
  rw [Matrix.det_fin_two_of]; linear_combination -rad_sq/4⟩

def glide : SL(2,ℝ) := ⟨!![1/2+rad,-tau/2;tau/2,1/2-rad],by
  rw [Matrix.det_fin_two_of]; linear_combination -rad_sq/4⟩

theorem glide_wall : glide = wall0*half := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> (simp [glide,wall0,half,Matrix.mul_apply,Fin.sum_univ_two]; try ring)

theorem wall0_sq : wall0*tilt wall0 = 1 := by
  have h := rad_sq
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [tilt,wall0,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination -h/4
  · ring
  · ring
  · linear_combination -h/4

/-- The square of the glide as a quaternion. -/
def glideQ : Hurwitz where
  a _ := -1
  b _ := 0
  c _ := 1
  d x := -Hurwitz.t x
  ia := IntegralCubic.one.neg
  ib := IntegralCubic.zero
  ic := IntegralCubic.one
  id := Hurwitz.integral_t.neg

theorem glide_sq : (glide*tilt glide).val = realMatrix glideQ := by
  have h := rad_sq
  rw [realMatrix_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tilt,glide,Matrix.mul_apply,Fin.sum_univ_two,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis,glideQ] <;>
    simp only [rad,tau] at h ⊢
  · linear_combination h/4
  · ring
  · ring
  · linear_combination h/4

theorem glideQ_norm : glideQ.nrd Hurwitz.eta = 1 := by
  rw [←realMatrix_det,←glide_sq]; exact (glide*tilt glide).property

theorem glide_trace {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) :
    |(glide*tilt glide) 0 0+(glide*tilt glide) 1 1| = 2*cosh (L/4/2) := by
  rw [glide_sq,matrix_trace,show L/4/2 = L/8 by ring,ref.polygon]
  have e : 2*(1/2+cos (2*π/7)) = 1+Hurwitz.eta := by rw [Standard.eta_cos]; ring
  have p := Hurwitz.eta_spec.2
  have t2 := tau_sq
  have q : glideQ.trace Hurwitz.eta = 1+Hurwitz.eta := by
    simp only [Hurwitz.trace,glideQ]
    change 2*(-1:ℝ)+1-tau*(-tau) = _
    linear_combination t2
  rw [e,q,abs_of_pos (by linarith)]

/-- The eighth power of the glide is a deck transformation, up to sign. -/
theorem glide_deck : (glide*tilt glide)^4 ∈ signed := by
  let r := glideQ.mul glideQ
  let q := r.mul r
  have n : q.nrd Hurwitz.eta = 1 := by
    simp only [q,r,Hurwitz.mul_nrd,glideQ_norm,mul_one]
  have m : ((glide*tilt glide)^4).val = realMatrix q := by
    rw [show (glide*tilt glide)^4 = (glide*tilt glide*(glide*tilt glide))*(glide*tilt glide*(glide*tilt glide)) by
      rw [pow_succ,pow_succ,pow_two]; simp only [mul_assoc]]
    simp only [q,r,realMatrix_mul,←glide_sq]; rfl
  have g : glideQ.reduce = ⟨2,-1,-1,1⟩ := by
    simp only [Hurwitz.reduce,glideQ]
    rw [residue_neg IntegralCubic.one,residue_one,residue_zero,
      residue_neg Hurwitz.integral_t,residue_t]
    ext <;> decide
  have e : q.neg.reduce = Mat.id := by
    rw [Hurwitz.reduce_neg]
    simp only [q,r,Hurwitz.reduce_mul,g]
    ext <;> decide
  right
  obtain ⟨w,a,b,c⟩ := q.neg.kernel e
  have nn : q.neg.nrd Hurwitz.eta = 1 := by rw [←n]; simp [Hurwitz.neg,Hurwitz.nrd]
  have k : (-((glide*tilt glide)^4)).val = realMatrix w.principal := by
    rw [realMatrix_entries,a,b,←realMatrix_entries]
    change -((glide*tilt glide)^4).val = _
    rw [m]
    simp only [realMatrix,Hurwitz.neg]
    rw [←map_neg]; rfl
  change (-((glide*tilt glide)^4)).val ∈ KSV.level
  rw [k]
  exact KSV.mem _ (c.trans nn)

theorem vertical_ne {L : ℝ} (hL : 0 < L) : exp (-L/2) < exp (L/2) := exp_lt_exp.mpr (by linarith)

/-- A matrix commuting with a dilation is a dilation up to sign. -/
theorem commute_diag {X : SL(2,ℝ)} {L : ℝ} (hL : 0 < L) (h : X*vertical L = vertical L*X) :
    X.val 0 1 = 0 ∧ X.val 1 0 = 0 := by
  have ne := vertical_ne hL
  have h' := congrArg Subtype.val h
  change X.val*(vertical L).val = (vertical L).val*X.val at h'
  have a := congrFun (congrFun h' 0) 1
  have b := congrFun (congrFun h' 1) 0
  simp [vertical,Matrix.mul_apply,Fin.sum_univ_two] at a b
  constructor
  · have : X.val 0 1*(exp (L/2)-exp (-L/2)) = 0 := by linear_combination -a
    rcases mul_eq_zero.mp this with k|k
    · exact k
    · linarith
  · have : X.val 1 0*(exp (L/2)-exp (-L/2)) = 0 := by linear_combination b
    rcases mul_eq_zero.mp this with k|k
    · exact k
    · linarith

theorem ext4 {X Y : SL(2,ℝ)} (a : X.val 0 0 = Y.val 0 0) (b : X.val 0 1 = Y.val 0 1)
    (c : X.val 1 0 = Y.val 1 0) (d : X.val 1 1 = Y.val 1 1) : X = Y := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

theorem vertical_entries (s : ℝ) : (vertical s).val 0 0 = exp (s/2) ∧ (vertical s).val 0 1 = 0 ∧
    (vertical s).val 1 0 = 0 ∧ (vertical s).val 1 1 = exp (-s/2) := by simp [vertical]

/-- A diagonal matrix whose square is a dilation is the dilation by half. -/
theorem diag_root {X : SL(2,ℝ)} {s : ℝ} (o1 : X.val 0 1 = 0) (o2 : X.val 1 0 = 0)
    (h : X*tilt X = vertical (2*s) ∨ X*tilt X = -vertical (2*s)) : X = vertical s ∨ X = -vertical s := by
  have v := vertical_entries s
  have det := X.property
  rw [Matrix.det_fin_two,o1,zero_mul,sub_zero] at det
  have sq : X.val 0 0*X.val 0 0 = exp s := by
    rcases h with h|h
    · have k := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simpa [tilt,vertical,Matrix.mul_apply,Fin.sum_univ_two,o1,o2] using k
    · have k := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      have e := exp_pos s
      simp [tilt,vertical,Matrix.mul_apply,Fin.sum_univ_two,o1,o2] at k
      nlinarith only [k,e,mul_self_nonneg (X.val 0 0)]
  have m : exp (s/2)*exp (s/2) = exp s := by rw [←exp_add]; congr 1; ring
  have n : exp (s/2)*exp (-s/2) = 1 := by rw [←exp_add,show s/2+-s/2 = 0 by ring,exp_zero]
  have p := exp_pos (s/2)
  rcases mul_self_eq_mul_self_iff.mp (sq.trans m.symm) with k|k
  · left
    refine ext4 (k.trans v.1.symm) (o1.trans v.2.1.symm) (o2.trans v.2.2.1.symm) ?_
    rw [v.2.2.2]; rw [k] at det
    exact mul_left_cancel₀ p.ne' (det.trans n.symm)
  · right
    refine ext4 ?_ ?_ ?_ ?_
    · change _ = -(vertical s).val 0 0; rw [k,v.1]
    · change _ = -(vertical s).val 0 1; rw [o1,v.2.1,neg_zero]
    · change _ = -(vertical s).val 1 0; rw [o2,v.2.2.1,neg_zero]
    · change _ = -(vertical s).val 1 1; rw [v.2.2.2]
      rw [k] at det
      exact mul_left_cancel₀ p.ne' (by linarith)

/-- The coordinate of the axis: the glide translates by an eighth and the wall
reverses. -/
theorem glide_axis {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) : ∃ B : SL(2,ℝ),
    (glide*tilt B = B*vertical (L/8) ∨ glide*tilt B = -(B*vertical (L/8))) ∧
    (wall0*tilt B = B*half ∨ wall0*tilt B = -(B*half)) ∧ vertical L ∈ deck B := by
  have hL : 0 < L := by have := ref.bounds.1; linarith
  obtain ⟨B,hB⟩ := conjugate (show 0 < L/4 by linarith) (glide_trace ref)
  set E := glide*tilt glide with hE
  set V := vertical (L/4) with hV
  let X := B⁻¹*glide*tilt B
  have tE : tilt E*tilt glide = tilt glide*E := by rw [hE,map_mul,tilt_tilt,mul_assoc]
  have gE : glide*tilt E = E*glide := by rw [hE,map_mul,tilt_tilt,mul_assoc]
  have comm : X*V = V*X := by
    rcases hB with h|h
    · have a : B*V = E*B := by rw [←h]; group
      have b : tilt B*V = tilt E*tilt B := by
        have := congrArg tilt a; rwa [map_mul,map_mul,hV,tilt_vertical,←hV] at this
      calc X*V = B⁻¹*glide*(tilt B*V) := by simp only [X,mul_assoc]
        _ = B⁻¹*(glide*tilt E)*tilt B := by rw [b]; simp only [mul_assoc]
        _ = B⁻¹*(E*B)*(B⁻¹*glide*tilt B) := by rw [gE]; group
        _ = V*X := by rw [←a,inv_mul_cancel_left]
    · have a : B*V = -E*B := by rw [←h]; group
      have b : tilt B*V = -tilt E*tilt B := by
        have := congrArg tilt a; rwa [map_mul,map_mul,hV,tilt_vertical,←hV,tilt_neg] at this
      calc X*V = B⁻¹*glide*(tilt B*V) := by simp only [X,mul_assoc]
        _ = -(B⁻¹*(glide*tilt E)*tilt B) := by rw [b]; simp only [mul_assoc,neg_mul,mul_neg]
        _ = B⁻¹*(-E*B)*(B⁻¹*glide*tilt B) := by
          rw [gE]; simp only [neg_mul,mul_neg,mul_assoc,mul_inv_cancel_left]
        _ = V*X := by rw [←a,inv_mul_cancel_left]
  obtain ⟨o1,o2⟩ := commute_diag (by linarith) comm
  have XX : X*tilt X = B⁻¹*E*B := by
    simp only [X,map_mul,map_inv,tilt_tilt]; rw [hE]; group
  have sq : X*tilt X = vertical (2*(L/8)) ∨ X*tilt X = -vertical (2*(L/8)) := by
    rw [XX,show 2*(L/8) = L/4 by ring,←hV]
    rcases hB with h|h
    · left; rw [←h]; group
    · right
      have : E = -(B*V*B⁻¹) := by rw [h,neg_neg]
      rw [this]; simp only [mul_neg,neg_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  have hX := diag_root o1 o2 sq
  let Y := B⁻¹*wall0*tilt B
  have YY : Y*tilt Y = 1 := by
    simp only [Y,map_mul,map_inv,tilt_tilt]
    calc _ = B⁻¹*(wall0*tilt wall0)*B := by group
      _ = 1 := by rw [wall0_sq]; group
  have YX : Y*tilt X = B⁻¹*tilt half*B := by
    simp only [X,Y,map_mul,map_inv,tilt_tilt,glide_wall]
    calc _ = B⁻¹*(wall0*tilt wall0)*tilt half*B := by group
      _ = _ := by rw [wall0_sq]; group
  have tr : (Y*tilt X).val 0 0+(Y*tilt X).val 1 1 = 0 := by
    rw [YX]
    have h := Matrix.trace_mul_cycle (B⁻¹).val (tilt half).val B.val
    have i : B.val*(B⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [i,one_mul] at h
    have k : ((B⁻¹).val*(tilt half).val*B.val) 0 0+((B⁻¹).val*(tilt half).val*B.val) 1 1 = 0 := by
      rw [←Matrix.trace_fin_two,h,Matrix.trace_fin_two]; simp [tilt,half]
    exact k
  have dy := Y.property
  rw [Matrix.det_fin_two] at dy
  have y1 := congrFun (congrFun (congrArg Subtype.val YY) 0) 0
  have y2 := congrFun (congrFun (congrArg Subtype.val YY) 1) 1
  simp [tilt,Matrix.mul_apply,Fin.sum_univ_two] at y1 y2 tr
  have eq : Y.val 0 0 = Y.val 1 1 := by
    have : (Y.val 0 0-Y.val 1 1)^2 = 0 := by linear_combination y1+y2-2*dy
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp this]
  have z : Y.val 0 0 = 0 := by
    have dx := X.property
    rw [Matrix.det_fin_two,o1,zero_mul,sub_zero] at dx
    rw [o1,o2] at tr
    have f : Y.val 0 0*(X.val 0 0+X.val 1 1) = 0 := by rw [←eq] at tr; linear_combination tr
    rcases mul_eq_zero.mp f with k|k
    · exact k
    · exfalso
      have : X.val 1 1 = -X.val 0 0 := by linarith
      rw [this] at dx
      nlinarith [mul_self_nonneg (X.val 0 0)]
  have z' : Y.val 1 1 = 0 := eq ▸ z
  rw [z,z',zero_mul,zero_sub] at dy
  have q0 : Y.val 0 1 ≠ 0 := by intro h; rw [h] at dy; norm_num at dy
  set θ := log |Y.val 0 1| with hθ
  have eθ : exp θ = |Y.val 0 1| := exp_log (abs_pos.mpr q0)
  have half2 (x : ℝ) : exp (x/2)*exp (x/2) = exp x := by rw [←exp_add]; congr 1; ring
  have half3 (x : ℝ) : exp (x/2)*exp (-x/2) = 1 := by rw [←exp_add,show x/2+-x/2 = 0 by ring,exp_zero]
  have YV : Y*vertical θ = vertical θ*half ∨ Y*vertical θ = -(vertical θ*half) := by
    have w := vertical_entries θ
    have key (ε : ℝ) (h1 : Y.val 0 1 = -ε*exp θ) (h2 : Y.val 1 0*exp θ = ε) (e : ε*ε = 1) :
        (Y*vertical θ).val = ε • (vertical θ*half).val := by
      have p1 := exp_pos (θ/2)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [vertical,half,Matrix.mul_apply,Fin.sum_univ_two,z,z']
      · rw [h1,←half2 θ]; linear_combination -ε*exp (θ/2)*half3 θ
      · rw [←h2,←half2 θ]; linear_combination -Y.val 1 0*exp (θ/2)*half3 θ
    rcases lt_or_gt_of_ne q0 with h|h
    · left
      rw [abs_of_neg h] at eθ
      have k := key 1 (by linarith) (by rw [eθ]; linarith) (by norm_num)
      rw [one_smul] at k; exact Subtype.ext k
    · right
      rw [abs_of_pos h] at eθ
      have k := key (-1) (by linarith) (by rw [eθ]; linarith) (by norm_num)
      apply Subtype.ext
      rw [k,neg_smul,one_smul]; rfl
  refine ⟨B*vertical θ,?_,?_,?_⟩
  · have a : glide*tilt (B*vertical θ) = B*X*vertical θ := by
      simp only [X,map_mul,tilt_vertical]; group
    have c : vertical (L/8)*vertical θ = vertical θ*vertical (L/8) := by
      rw [←vertical_add,←vertical_add,add_comm]
    rw [a]
    rcases hX with h|h
    · left; rw [h,mul_assoc,c,mul_assoc]
    · right; rw [h,mul_neg,neg_mul,mul_assoc,c,mul_assoc]
  · have a : wall0*tilt (B*vertical θ) = B*(Y*vertical θ) := by
      simp only [Y,map_mul,tilt_vertical]; group
    rw [a]
    rcases YV with h|h
    · left; rw [h,mul_assoc]
    · right; rw [h,mul_neg,mul_assoc]
  · rw [deck_mem]
    have c : vertical θ*vertical L*(vertical θ)⁻¹ = vertical L := by
      rw [←vertical_inv,←vertical_add,←vertical_add]; congr 1; ring
    have v4 : vertical L = V^4 := by
      rw [hV,pow_succ,pow_succ,pow_two,←vertical_add,←vertical_add,←vertical_add]; congr 1; ring
    have e : B*vertical θ*vertical L*(B*vertical θ)⁻¹ = (B*V*B⁻¹)^4 := by
      calc _ = B*(vertical θ*vertical L*(vertical θ)⁻¹)*B⁻¹ := by group
        _ = _ := by rw [c,v4,conj_pow]
    rw [e]
    rcases hB with h|h
    · rw [h]; exact glide_deck
    · rw [h,Even.neg_pow (by decide)]; exact glide_deck

#print axioms glide_axis
#print axioms glide_deck
#print axioms glide_trace
end
end Klein.Core.Cylinder
