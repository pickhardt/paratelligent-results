import NZone

/-! # Crossing numbers with the lifts of a geodesic
The number of lifts of one geodesic crossed on the way between two points, counted
with sign, is additive and invariant. For an element of the group it is therefore a
homomorphism, and for a closed geodesic it is the signed number of crossings. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

/-- The lifts of the `j`-th geodesic. -/
abbrev Lines (j : ℕ) := S.Δ ⧸ Subgroup.zpowers (G.axis j)

open Classical in
/-- One on the right of a line, zero on the line and on its left. -/
def right (j : ℕ) (v : Sky) (L : Lines G j) : ℤ :=
  Quotient.liftOn' L (fun γ => if height G j (γ⁻¹ • v) < 0 then 1 else 0) (by
    intro a b e
    obtain ⟨n,hn⟩ := QuotientGroup.leftRel_apply.mp e
    have k : b⁻¹ = G.axis j^(-n)*a⁻¹ := by
      have : b = a*G.axis j^n := by rw [show G.axis j^n = a⁻¹*b from hn,mul_inv_cancel_left]
      rw [this,mul_inv_rev,zpow_neg]
    simp only [k,mul_smul,height_shift])

open Classical in
theorem right_mk (j : ℕ) (v : Sky) (γ : S.Δ) : right G j v (γ : Lines G j) = if height G j (γ⁻¹ • v) < 0 then 1 else 0 := rfl

variable {G}

theorem height_act (j : ℕ) (γ : S.Δ) : Continuous fun v : Sky => height G j (γ • v) := (height_cont j).comp (continuous_const_smul γ)

/-- On a connected set that misses the lifts nothing is crossed. -/
theorem right_constant {A : Set Sky} (hA : IsPreconnected A) {j : ℕ} {γ : S.Δ} (o : ∀ v ∈ A, height G j (γ⁻¹ • v) ≠ 0) {v w : Sky}
    (hv : v ∈ A) (hw : w ∈ A) : right G j v (γ : Lines G j) = right G j w (γ : Lines G j) := by
  classical
  have key {v w : Sky} (hv : v ∈ A) (hw : w ∈ A) (a : height G j (γ⁻¹ • v) < 0) : height G j (γ⁻¹ • w) < 0 := by
    by_contra b
    obtain ⟨x,hx,z⟩ := hA.intermediate_value hv hw (height_act j γ⁻¹).continuousOn ⟨a.le,not_lt.mp b⟩
    exact o x hx z
  rw [right_mk,right_mk]
  by_cases a : height G j (γ⁻¹ • v) < 0
  · rw [if_pos a,if_pos (key hv hw a)]
  · rw [if_neg a,if_neg fun b => a (key hw hv b)]

/-- Only finitely many lines separate two points. -/
theorem right_finite (h : S.Discrete) (j : ℕ) (v w : Sky) : (Function.support fun L => right G j v L-right G j w L).Finite := by
  let K : Set Sky := S.plane '' segment ℝ (S.plane.symm v) (S.plane.symm w)
  have cK : IsCompact K := by
    refine IsCompact.image ?_ S.plane.continuous
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have pK : IsPreconnected K := (convex_segment _ _).isPreconnected.image _ S.plane.continuous.continuousOn
  have vK : v ∈ K := ⟨_,left_mem_segment _ _ _,S.plane.apply_symm_apply v⟩
  have wK : w ∈ K := ⟨_,right_mem_segment _ _ _,S.plane.apply_symm_apply w⟩
  let B : Set Sky := (fun p : V => spot G j p.1 p.2) '' (Icc 0 0 ×ˢ Icc 0 (l j))
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image (spot_cont G j)
  refine ((h K B cK hB).image fun γ : S.Δ => ((γ⁻¹ : S.Δ) : Lines G j)).subset ?_
  intro L hL
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
  have : ∃ x ∈ K, height G j (γ⁻¹ • x) = 0 := by
    by_contra! o
    exact hL (sub_eq_zero.mpr (right_constant pK o vK wK))
  obtain ⟨x,hx,z⟩ := this
  obtain ⟨n,s,hs,e⟩ := spot_period (G := G) j (γ⁻¹ • x)
  rw [z] at e
  refine ⟨G.axis j^n*γ⁻¹,?_,?_⟩
  · exact Nonempty.ne_empty ⟨(G.axis j^n*γ⁻¹) • x,⟨x,hx,rfl⟩,(0,s),⟨⟨le_rfl,le_rfl⟩,hs.1,hs.2.le⟩,by rw [mul_smul,e]⟩
  · refine QuotientGroup.eq.mpr ⟨n,?_⟩
    group

variable (G)

/-- The signed number of lines crossed from `w` to `v`. -/
def climb (j : ℕ) (v w : Sky) : ℤ := ∑ᶠ L : Lines G j, (right G j v L-right G j w L)

variable {G}

theorem climb_add (h : S.Discrete) (j : ℕ) (u v w : Sky) : climb G j u v+climb G j v w = climb G j u w := by
  rw [climb,climb,←finsum_add_distrib (right_finite h j u v) (right_finite h j v w)]
  exact finsum_congr fun L => by ring

theorem climb_self (j : ℕ) (v : Sky) : climb G j v v = 0 := by simp [climb]

theorem right_smul (j : ℕ) (g : S.Δ) (v : Sky) (L : Lines G j) : right G j (g • v) L = right G j v (g⁻¹ • L) := by
  classical
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
  change right G j (g • v) (γ : Lines G j) = right G j v ((g⁻¹*γ : S.Δ) : Lines G j)
  rw [right_mk,right_mk,mul_inv_rev,inv_inv,mul_smul]

theorem climb_smul (j : ℕ) (g : S.Δ) (v w : Sky) : climb G j (g • v) (g • w) = climb G j v w := by
  rw [climb,climb]
  simp only [right_smul]
  exact finsum_comp_equiv (MulAction.toPerm (g⁻¹ : S.Δ)) (f := fun L : Lines G j => right G j v L-right G j w L)

/-- The crossing number of an element does not depend on the starting point. -/
theorem climb_const (h : S.Discrete) (j : ℕ) (g : S.Δ) (v w : Sky) : climb G j (g • v) v = climb G j (g • w) w := by
  have a := climb_add (G := G) h j (g • v) (g • w) w
  have b := climb_add (G := G) h j (g • v) v w
  rw [climb_smul] at a
  linarith

/-- The crossing number as a homomorphism. -/
def turning (h : S.Discrete) (j : ℕ) (v : Sky) : S.Δ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (climb G j (g • v) v)
  map_one' := by rw [one_smul,climb_self]; rfl
  map_mul' g k := by
    rw [←ofAdd_add,mul_smul]
    rw [←climb_add h j (g • k • v) (k • v) v,climb_const h j g (k • v) v]

/-! ### Two geodesics -/

/-- The height of one geodesic above a line that it crosses at time `r`. -/
theorem height_line (i j : ℕ) (g : S.Δ) {r s : ℝ} (e : g • G.lift i r = G.lift j s) (t : ℝ) :
    height G j (g • G.lift i t) = -Lifted.det (G.tangent i r) (G.tangent j s)*Real.sinh (t-r) := by
  let T : Space := (Real.sinh r,Real.cosh r,0)
  have z : height G j (g • G.lift i r) = 0 := by rw [e,←spot_zero,height_spot]
  have split : (G.lift i t).val = Real.cosh (t-r) • (G.lift i r).val+Real.sinh (t-r) • G.pose i T := by
    change G.pose i _ = _ • G.pose i _+_
    rw [←map_smul,←map_smul,←map_add]
    congr 1
    have a : t = (t-r)+r := by ring
    conv_lhs => rw [a]
    ext <;> simp only [ray,T,Real.cosh_add,Real.sinh_add,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> ring
  have lin (x y : ℝ) (p q : Space) : rise (normal G j) (x • p+y • q) = x*rise (normal G j) p+y*rise (normal G j) q := by
    simp only [rise,lor,Lifted.dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have main : height G j (g • G.lift i t) = Real.cosh (t-r)*height G j (g • G.lift i r)+Real.sinh (t-r)*rise (normal G j) (g.val (G.pose i T)) := by
    change rise _ (g.val (G.lift i t).val) = _
    rw [split,map_add,map_smul,map_smul,lin]; rfl
  rw [main,z,mul_zero,zero_add]
  -- the direction in the frame at the crossing
  set x := G.path i r
  have hx : G.path j s = x := by
    change S.cls _ = S.cls _
    rw [←e]; exact (S.cls_eq.mpr ⟨g,rfl⟩).symm
  have hF := S.F_lorentz x
  have ti : S.F x (0,G.tangent i r) = (G.turn i r).val (G.pose i T) := by
    rw [←G.arrow_level,Geodesics.arrow]; exact (S.F x).apply_symm_apply _
  have tj : S.F x (0,G.tangent j s) = (G.turn j s).val (G.pose j (Real.sinh s,Real.cosh s,0)) := by
    rw [←G.arrow_level,Geodesics.arrow,hx]; exact (S.F x).apply_symm_apply _
  have bj : S.F x Lifted.base = (G.turn j s).val (G.pose j (ray s (1,0))) := by rw [G.turn_spec,hx]
  have gg : G.turn j s*g = G.turn i r := by
    have k : (G.turn j s*g) • G.lift i r = G.turn i r • G.lift i r := by
      apply Subtype.ext
      rw [mul_smul,e]
      change (G.turn j s).val (G.pose j _) = (G.turn i r).val (G.pose i _)
      rw [G.turn_spec,G.turn_spec,hx]
    have : ((G.turn i r)⁻¹*(G.turn j s*g)) • G.lift i r = G.lift i r := by rw [mul_smul,k,inv_smul_smul]
    exact (inv_mul_eq_one.mp (G.free _ (G.lift i r).property (congrArg Subtype.val this))).symm
  let N := (S.F x).symm ((G.turn j s).val (normal G j))
  have hN : S.F x N = (G.turn j s).val (normal G j) := (S.F x).apply_symm_apply _
  have lj := S.lorentz _ (G.turn j s).property
  have n0 : lor N Lifted.base = 0 := by
    rw [←hF.inner,hN,bj,lj.inner,normal,(G.posed j).inner]; simp [lor,Lifted.dot,ray]
  have n1 : lor N (0,G.tangent j s) = 0 := by
    rw [←hF.inner,hN,tj,lj.inner,normal,(G.posed j).inner]; simp [lor,Lifted.dot]
  have n2 : det3 Lifted.base (0,G.tangent j s) N = 1 := by
    rw [←hF.volume,hN,tj,bj,lj.volume,normal,(G.posed j).volume]
    simp only [det3,Lifted.det,ray]; linear_combination Real.cosh_sq_sub_sinh_sq s
  have goal : rise (normal G j) (g.val (G.pose i T)) = -lor N (0,G.tangent i r) := by
    rw [rise,←hF.inner N,hN,ti,←gg]
    change _ = -lor _ ((G.turn j s).val (g.val (G.pose i T)))
    rw [lj.inner]
  have u := G.tangent_unit j s
  rw [goal]
  simp only [lor,Lifted.dot,Lifted.base,det3,Lifted.det,Lifted.unit] at n0 n1 n2 u ⊢
  have m0 : N.1 = 0 := by linarith
  have m1 : N.2.1 = -(G.tangent j s).2 := by linear_combination -N.2.1*u-(G.tangent j s).1*n1-(G.tangent j s).2*n2+(G.tangent j s).1*0*m0
  have m2 : N.2.2 = (G.tangent j s).1 := by linear_combination -N.2.2*u-(G.tangent j s).2*n1+(G.tangent j s).1*n2
  rw [m0,m1,m2]; ring

#print axioms turning
#print axioms height_line
end
end Klein.Fuchs
