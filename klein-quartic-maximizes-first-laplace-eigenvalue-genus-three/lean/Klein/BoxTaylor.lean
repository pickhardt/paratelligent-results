import MetricSeam
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A Taylor bound for the long segments used before localization.
The input slopes may be much larger than the small ones in the final path estimate. -/
namespace Klein.Box
open Real Set Finset Seam
set_option maxHeartbeats 2400000
noncomputable section

theorem increment {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (d : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt f (g y) y) :
    ∃ y ∈ Icc (0:ℝ) 1, f x - f 0 = g y * x := by
  rcases hx.1.eq_or_lt with e | pos
  · subst x; exact ⟨0,hx,by ring⟩
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope f g pos
    (fun z hz => (d z ⟨hz.1,hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => d z ⟨hz.1.le,hz.2.le.trans hx.2⟩)
  rw [sub_zero,eq_div_iff pos.ne'] at e
  exact ⟨y,⟨hy.1.le,hy.2.le.trans hx.2⟩,e.symm⟩

theorem taylor {a : Jet} {K : ℝ} (p : Valid a (2*K)) :
    a.f 0 + a.g 0 ≤ a.f 1 ∧ a.f 1 ≤ a.f 0 + a.g 0 + K := by
  have l (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      a.g 0 ≤ a.g x ∧ a.g x ≤ a.g 0 + 2*K*x := by
    obtain ⟨y,hy,e⟩ := increment (f:=a.g) (g:=a.h) hx (fun t ht => (p t ht).2.1)
    obtain ⟨lo,hi⟩ := (p y hy).2.2
    constructor
    · linarith only [e,mul_nonneg lo hx.1]
    · linarith only [e,mul_le_mul_of_nonneg_right hi hx.1]
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  constructor
  · obtain ⟨y,hy,e⟩ := increment (f:=a.f) (g:=a.g) one (fun t ht => (p t ht).1)
    linarith only [e,(l y hy).1]
  · let F := fun t => a.f t - K*(t*t)
    let G := fun t => a.g t - 2*K*t
    have d (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt F (G y) y := by
      have h := hasDerivAt_id' y
      dsimp only [F,G]
      convert (p y hy).1.sub ((h.mul h).const_mul K) using 1; ring
    obtain ⟨y,hy,e⟩ := increment (f:=F) (g:=G) one d
    dsimp only [F,G] at e
    linarith only [e,(l y hy).2]

theorem tightSl (r u : ℝ) (ht : ∀ x ∈ Icc (0:ℝ) 1, 1.96465 ≤ r+u*x) :
    Valid (sl r u) (0.0844*u^2) := by
  intro t ht'
  obtain ⟨f,g,l,_⟩ := sl_valid r u (fun x hx => le_trans (by norm_num) (ht x hx)) t ht'
  refine ⟨f,g,l,?_⟩
  have lb : 7.1 ≤ exp (r+u*t) := by
    apply le_trans _ (exp_le_exp_of_le (ht t ht'))
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.96465) 8)
  have nr : exp (-(r+u*t)) ≤ 0.2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]; linarith
  have s : 3.45 ≤ sinh (r+u*t) := by rw [sinh_eq]; linarith
  have sq : 1 ≤ 0.0844*sinh (r+u*t)^2 := by nlinarith
  change u^2 / sinh (r+u*t)^2 ≤ _
  rw [div_le_iff₀ (sq_pos_of_pos (show 0 < sinh (r+u*t) by linarith))]
  linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg u)]

/-- One log seam factor restricted to a segment from the center of a cell
to a possible point. The half widths of the three cuffs are i,j,k. -/
structure Piece where
  p : ℝ
  q : ℝ
  r : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  d : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  hu : |u| ≤ i
  hv : |v| ≤ j
  hw : |w| ≤ k
  hd : d^2 = v^2
  hr : ∀ x ∈ Icc (0:ℝ) 1, 1.96465 ≤ r + u*x
  ht : ∀ x ∈ Icc (0:ℝ) 1, 1.96465 ≤ t + d*x

def Piece.jet (a : Piece) : Jet :=
  half (plus (plus (cl a.p ((a.u+a.v+a.w)/2)) (cl a.q ((a.u+a.v-a.w)/2)))
    (plus (sl a.r a.u) (sl a.t a.d)))

def Piece.error (a : Piece) := (a.i+a.j+a.k)^2/8 + 0.0211*(a.i^2+a.j^2)
theorem Piece.bound (a : Piece) : Valid a.jet (2*a.error) := by
  apply Valid.mono (Valid.half (Valid.plus
    (Valid.plus (cl_valid _ _) (cl_valid _ _))
    (Valid.plus (tightSl _ _ a.hr) (tightSl _ _ a.ht))))
  have h (x y : ℝ) (e : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) e 2
  have u := (abs_add_le a.u a.v).trans (add_le_add a.hu a.hv)
  have sum : (a.u+a.v)^2+a.w^2 ≤ (a.i+a.j+a.k)^2 := by
    linarith only [h _ _ u,h _ _ a.hw,mul_nonneg ((abs_nonneg _).trans u)
      ((abs_nonneg _).trans a.hw)]
  unfold Piece.error
  linarith only [h _ _ a.hu,h _ _ a.hv,a.hd,sum]

structure Exponent where
  a : ℝ
  b : ℝ
  pieces : List Piece

def combine : List Piece → Jet
  | [] => aff 0 0
  | p::ps => plus p.jet (combine ps)

def Exponent.jet (p : Exponent) : Jet := plus (aff p.a p.b) (combine p.pieces)
def Exponent.error (p : Exponent) := (p.pieces.map Piece.error).sum

theorem Exponent.bound (p : Exponent) : Valid p.jet (2*p.error) := by
  have hs (ps : List Piece) : Valid (combine ps) (2*(ps.map Piece.error).sum) := by
    induction ps with
    | nil => simpa [combine] using aff_valid 0 0
    | cons t ts ih =>
      simpa only [combine,List.map_cons,List.sum_cons,mul_add] using t.bound.plus ih
  simpa [Exponent.jet,Exponent.error] using (aff_valid p.a p.b).plus (hs p.pieces)

theorem secant {R x : ℝ} (h : |x| ≤ R) :
    exp x ≤ cosh R + sinh R/R*x := by
  rcases (abs_nonneg x).trans h |>.eq_or_lt with t|pos
  · subst R
    have e := abs_nonpos_iff.mp h
    simp [e]
  have d : 0 < 2*R := by positivity
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have l : 0 ≤ (R-x)/(2*R) := div_nonneg (by linarith) d.le
  have u : 0 ≤ (R+x)/(2*R) := div_nonneg (by linarith) d.le
  have e : (R-x)/(2*R)+(R+x)/(2*R) = 1 := by field_simp; ring
  have q := convexOn_exp.2 (mem_univ (-R)) (mem_univ R) l u e
  simp only [smul_eq_mul] at q
  rw [show (R-x)/(2*R)*(-R)+(R+x)/(2*R)*R = x by field_simp; ring] at q
  apply q.trans
  rw [cosh_eq,sinh_eq]
  exact le_of_eq (by field_simp; ring)

#print axioms Exponent.bound
#print axioms secant
end
end Klein.Box
