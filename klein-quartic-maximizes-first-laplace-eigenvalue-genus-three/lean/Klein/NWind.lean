import NLines

/-! # Crossing numbers of closed geodesics
The lines crossed on the way along one period of a closed geodesic correspond to its
crossings with the other geodesic, with the same signs. By Poincaré duality the
crossing number of every element is an intersection number in homology. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Pf Pf.Homology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

theorem lift_shift (i : ℕ) (n : ℤ) (s : ℝ) : G.axis i^n • G.lift i s = G.lift i (s+n*l i) := by
  rw [←spot_zero,←spot_zero,spot_shift]

theorem lift_cont (i : ℕ) : Continuous (G.lift i) := by
  have k : Continuous fun s : ℝ => ((Real.cosh s,Real.sinh s*1,Real.sinh s*0) : Space) :=
    Real.continuous_cosh.prodMk ((Real.continuous_sinh.mul continuous_const).prodMk (Real.continuous_sinh.mul continuous_const))
  exact ((G.pose i).continuous.comp k).subtype_mk _

theorem lift_inj (i : ℕ) {s t : ℝ} (e : G.lift i s = G.lift i t) : s = t := by
  rw [←spot_zero,←spot_zero] at e; exact (spot_inj G e).2

/-- A time just before zero after which there is no crossing until zero. -/
theorem quiet (i j : ℕ) (ne : i ≠ j) : ∃ t < 0, -l i < t ∧ ∀ r ∈ Ico t 0, ∀ s, G.path i r ≠ G.path j s := by
  let R : Finset ℝ := insert 0 ((G.family.pairs i j).image Prod.fst)
  have hR : R.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have lt : R.max' hR < l i := by
    refine (Finset.max'_lt_iff _ _).mpr fun r hr => ?_
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact G.positive i
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
      exact (G.family.mem.mp hp).2.1.2
  have pos : 0 ≤ R.max' hR := R.le_max' _ (Finset.mem_insert_self _ _)
  obtain ⟨u,u1,u2⟩ := exists_between lt
  refine ⟨u-l i,by linarith,by linarith,fun r hr s e => ?_⟩
  obtain ⟨z,hz,ez⟩ := G.family.inPeriod j s
  have e' : G.path i (r+l i) = G.path j z := by
    have a := path_shift (G := G) i 1 r
    rw [Int.cast_one,one_mul] at a
    exact a.trans (e.trans ez.symm)
  have m : (r+l i,z) ∈ G.family.pairs i j := by
    refine G.family.mem.mpr ⟨ne,⟨?_,?_⟩,hz,e'⟩
    · change 0 ≤ r+l i; linarith [hr.1]
    · change r+l i < l i; linarith [hr.2]
  have := R.le_max' (r+l i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,m,rfl⟩))
  linarith [hr.1]

/-- The change across a line that is crossed. -/
theorem right_cross {i j : ℕ} (ne : i ≠ j) {γ : S.Δ} {r s t u : ℝ} (e : γ⁻¹ • G.lift i r = G.lift j s) (tr : t < r) (ru : r < u) :
    right G j (G.lift i u) (γ : Lines G j)-right G j (G.lift i t) (γ : Lines G j) =
      if 0 < Lifted.det (G.tangent i r) (G.tangent j s) then 1 else -1 := by
  classical
  have p : G.path i r = G.path j s := (S.cls_eq.mpr ⟨γ⁻¹,rfl⟩).trans (congrArg S.cls e)
  have d := G.transverse i j ne r s p
  have a := Real.sinh_pos_iff.mpr (sub_pos.mpr ru)
  have b := Real.sinh_neg_iff.mpr (sub_neg.mpr tr)
  rw [right_mk,right_mk,height_line i j γ⁻¹ e,height_line i j γ⁻¹ e]
  rcases lt_or_gt_of_ne d with n|n
  · have x : ¬ -Lifted.det (G.tangent i r) (G.tangent j s)*Real.sinh (u-r) < 0 := not_lt.mpr (mul_pos (neg_pos.mpr n) a).le
    have y : -Lifted.det (G.tangent i r) (G.tangent j s)*Real.sinh (t-r) < 0 := mul_neg_of_pos_of_neg (neg_pos.mpr n) b
    rw [if_neg x,if_pos y,if_neg (not_lt.mpr n.le)]; norm_num
  · have x : -Lifted.det (G.tangent i r) (G.tangent j s)*Real.sinh (u-r) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr n) a
    have y : ¬ -Lifted.det (G.tangent i r) (G.tangent j s)*Real.sinh (t-r) < 0 := not_lt.mpr (mul_pos_of_neg_of_neg (neg_lt_zero.mpr n) b).le
    rw [if_pos x,if_neg y,if_pos n]; norm_num

open Classical in
/-- The line crossed at a pair of parameters. -/
def lineAt (G : Geodesics S l) (i j : ℕ) (p : V) : S.Δ :=
  if h : ∃ γ : S.Δ, γ⁻¹ • G.lift i p.1 = G.lift j p.2 then h.choose else 1

theorem line_spec {i j : ℕ} {p : V} (e : G.path i p.1 = G.path j p.2) : (lineAt G i j p)⁻¹ • G.lift i p.1 = G.lift j p.2 := by
  have h : ∃ γ : S.Δ, γ⁻¹ • G.lift i p.1 = G.lift j p.2 := by
    obtain ⟨g,hg⟩ := S.cls_eq.mp e
    exact ⟨g⁻¹,by rw [inv_inv]; exact Subtype.ext hg⟩
  rw [lineAt,dif_pos h]; exact h.choose_spec

/-- The crossing number along a closed geodesic. -/
theorem climb_axis (h : S.Discrete) {i j : ℕ} (ne : i ≠ j) (v : Sky) :
    climb G j (G.axis i • v) v = ∑ p ∈ G.family.pairs i j, G.family.sign i j p := by
  obtain ⟨t,t0,tl,no⟩ := quiet (G := G) i j ne
  have shift : G.axis i • G.lift i t = G.lift i (t+l i) := by
    have := lift_shift (G := G) i 1 t
    rwa [zpow_one,Int.cast_one,one_mul] at this
  rw [climb_const h j (G.axis i) v (G.lift i t),shift,climb]
  let f : Lines G j → ℤ := fun L => right G j (G.lift i (t+l i)) L-right G j (G.lift i t) L
  have val (p : V) (hp : p ∈ (↑(G.family.pairs i j) : Set V)) : G.family.sign i j p = f (lineAt G i j p : Lines G j) := by
    have m := G.family.mem.mp hp
    have r0 := m.2.1.1
    have r1 : p.1 < t+l i := by
      by_contra q
      refine no (p.1-l i) ⟨by linarith,by linarith [m.2.1.2]⟩ p.2 ?_
      have a := path_shift (G := G) i (-1) p.1
      rw [show p.1+((-1:ℤ):ℝ)*l i = p.1-l i by push_cast; ring] at a
      exact a.trans m.2.2.2
    exact (right_cross ne (line_spec m.2.2.2) (t0.trans_le r0) r1).symm
  have bij : BijOn (fun p : V => (lineAt G i j p : Lines G j)) (↑(G.family.pairs i j) : Set V) (Function.support f) := by
    refine ⟨fun p hp => ?_,?_,?_⟩
    · change f _ ≠ 0
      rw [←val p hp,Family.sign]; split <;> norm_num
    · intro p hp q hq e
      have mp := G.family.mem.mp hp
      have mq := G.family.mem.mp hq
      obtain ⟨n,hn⟩ := QuotientGroup.eq.mp e
      have a := line_spec mp.2.2.2
      have b := line_spec mq.2.2.2
      have g : (lineAt G i j p)⁻¹ • G.lift i q.1 = G.lift j (q.2+n*l j) := by
        have : (lineAt G i j p)⁻¹ = G.axis j^n*(lineAt G i j q)⁻¹ := by
          rw [show G.axis j^n = (lineAt G i j p)⁻¹*lineAt G i j q from hn,mul_inv_cancel_right]
        rw [this,mul_smul,b,lift_shift]
      have z := height_line i j (lineAt G i j p)⁻¹ a q.1
      rw [g,←spot_zero,height_spot] at z
      have d := G.transverse i j ne p.1 p.2 mp.2.2.2
      have r : q.1 = p.1 := by
        rcases mul_eq_zero.mp z.symm with k|k
        · exact absurd (neg_eq_zero.mp k) d
        · exact sub_eq_zero.mp (Real.sinh_eq_zero.mp k)
      rw [r,a] at g
      have s := lift_inj j g
      have lp := G.positive j
      have pq := mp.2.2.1
      have qq := mq.2.2.1
      have n0 : n = 0 := by
        have x : (n:ℝ)*l j < 1*l j := by linarith [pq.2,qq.1]
        have y : (-1:ℝ)*l j < n*l j := by linarith [pq.1,qq.2]
        have x' : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right x lp.le
        have y' : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right y lp.le
        omega
      refine Prod.ext r.symm ?_
      rw [s,n0]; simp
    · intro L hL
      obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
      have ex : ∃ r ∈ Icc t (t+l i), height G j (γ⁻¹ • G.lift i r) = 0 := by
        by_contra! o
        have o' : ∀ v ∈ G.lift i '' Icc t (t+l i), height G j (γ⁻¹ • v) ≠ 0 := by
          rintro _ ⟨r,hr,rfl⟩; exact o r hr
        have lp := (G.positive i).le
        exact hL (sub_eq_zero.mpr (right_constant (isPreconnected_Icc.image _ (lift_cont i).continuousOn) o'
          (mem_image_of_mem _ (right_mem_Icc.mpr (by linarith))) (mem_image_of_mem _ (left_mem_Icc.mpr (by linarith)))))
      obtain ⟨r,hr,z⟩ := ex
      obtain ⟨n,s,hs,e⟩ := spot_period (G := G) j (γ⁻¹ • G.lift i r)
      rw [z,spot_zero,←mul_smul] at e
      have pe : G.path i r = G.path j s := (S.cls_eq.mpr ⟨G.axis j^n*γ⁻¹,rfl⟩).trans (congrArg S.cls e)
      have r0 : 0 ≤ r := by
        by_contra q
        exact no r ⟨hr.1,not_le.mp q⟩ s pe
      have mem : (r,s) ∈ G.family.pairs i j := G.family.mem.mpr ⟨ne,⟨r0,by linarith [hr.2]⟩,hs,pe⟩
      refine ⟨(r,s),mem,?_⟩
      have b := line_spec (G := G) (p := (r,s)) pe
      have same : (lineAt G i j (r,s))⁻¹ = G.axis j^n*γ⁻¹ := by
        have k : ((G.axis j^n*γ⁻¹)⁻¹*(lineAt G i j (r,s))⁻¹) • G.lift i r = G.lift i r := by
          rw [mul_smul,b,←e,inv_smul_smul]
        exact (inv_mul_eq_one.mp (G.free _ (G.lift i r).property (congrArg Subtype.val k))).symm
      refine QuotientGroup.eq.mpr ⟨n,?_⟩
      change G.axis j^n = (lineAt G i j (r,s))⁻¹*γ
      rw [same,inv_mul_cancel_right]
  calc ∑ᶠ L, f L = ∑ᶠ L ∈ Function.support f, f L := (finsum_mem_support f).symm
    _ = ∑ᶠ p ∈ (↑(G.family.pairs i j) : Set V), G.family.sign i j p := (finsum_mem_eq_of_bijOn _ bij val).symm
    _ = _ := finsum_mem_coe_finset _ _

variable {c : Primitive.L}

/-- A simple closed geodesic does not cross its own lifts. -/
theorem climb_simple (h : S.Discrete) (E : Embedded G c) {i : ℕ} (hi : i ∈ c) (v : Sky) : climb G i (G.axis i • v) v = 0 := by
  rw [climb_const h i (G.axis i) v (G.lift i 0),climb]
  refine (finsum_congr fun L => ?_).trans finsum_zero
  obtain ⟨γ,rfl⟩ := QuotientGroup.mk_surjective L
  have shift : G.axis i • G.lift i 0 = G.lift i (0+l i) := by
    have := lift_shift (G := G) i 1 0
    rwa [zpow_one,Int.cast_one,one_mul] at this
  by_cases o : ∃ t, height G i (γ⁻¹ • G.lift i t) = 0
  · obtain ⟨t,z⟩ := o
    obtain ⟨_,n,e⟩ := foot_same E hi hi γ⁻¹ t z
    change right G i _ (γ : Lines G i)-right G i _ (γ : Lines G i) = 0
    rw [shift,right_mk,right_mk,e,height_shift,height_shift,←spot_zero,←spot_zero,height_spot,height_spot,sub_self]
  · push_neg at o
    rw [shift]
    refine sub_eq_zero.mpr (right_constant (isPreconnected_range (lift_cont (G := G) i)) ?_ ⟨_,rfl⟩ ⟨_,rfl⟩)
    rintro _ ⟨t,rfl⟩; exact o t

/-- The crossing number of an element with a curve of an embedded system. -/
theorem climb_homology (h : S.Discrete) (H : Homology G) (E : Embedded G c) {j : ℕ} (hj : j ∈ c) (g : S.Δ) (v : Sky) :
    climb G j (g • v) v = intersection (H.H g).toAdd (H.cycles.v j) := by
  have ax (i : ℕ) : climb G j (G.axis i • v) v = intersection (H.H (G.axis i)).toAdd (H.cycles.v j) := by
    by_cases e : i = j
    · subst e
      rw [climb_simple h E hj]
      have := skew (H.cycles.v i) (H.cycles.v i)
      change 0 = intersection (H.cycles.v i) (H.cycles.v i)
      omega
    · rw [climb_axis h e]; exact H.poincare i j
  let A : S.Δ →* Multiplicative ℤ := turning (G := G) h j v
  let B : S.Δ →* Multiplicative ℤ := (AddMonoidHom.toMultiplicative (form.flip (H.cycles.v j))).comp H.H
  have aB (g : S.Δ) : (B g).toAdd = intersection (H.H g).toAdd (H.cycles.v j) := rfl
  have aA (g : S.Δ) : (A g).toAdd = climb G j (g • v) v := rfl
  have eq : A g = B g := by
    by_cases z : g = 1
    · rw [z,map_one,map_one]
    · obtain ⟨i,n,b,_,rfl⟩ := G.powers g z
      have k : A (G.axis i) = B (G.axis i) := Multiplicative.toAdd.injective (by rw [aA,aB]; exact ax i)
      simp only [map_mul,map_inv,map_zpow,k]
      rw [mul_inv_cancel_comm,mul_inv_cancel_comm]
  rw [←aA,eq,aB]

#print axioms climb_axis
#print axioms climb_homology
end
end Klein.Fuchs
