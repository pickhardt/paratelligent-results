import NCurves

/-! # A measurable section of the covering
The covering map of the half-plane is injective on small open sets. A countable
family of them covers, and the local inverses combine to a measurable section. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Symmetry.Canonical
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

/-- A map with small injective neighbourhoods has a measurable section. -/
theorem measurable_section {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty X]
    {f : X → Y} (cf : Continuous f) (onto : Function.Surjective f)
    (loc : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U) : ∃ σ : Y → X, Measurable σ ∧ ∀ y, f (σ y) = y := by
  choose U hU iU using loc
  obtain ⟨C,cC,hC⟩ := TopologicalSpace.countable_cover_nhds (fun x => interior_mem_nhds.mpr (hU x))
  have ne : C.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have m : x ∈ ⋃ x ∈ C, interior (U x) := hC ▸ mem_univ _
    obtain ⟨y,hy⟩ := mem_iUnion.mp m
    obtain ⟨hy,_⟩ := mem_iUnion.mp hy
    exact ⟨y,hy⟩
  obtain ⟨c,rfl⟩ := cC.exists_eq_range ne
  let V : ℕ → Set X := fun n => interior (U (c n))
  have oV (n) : MeasurableSet (V n) := isOpen_interior.measurableSet
  have emb (n) : MeasurableEmbedding ((V n).restrict f) :=
    cf.continuousOn.measurableEmbedding (oV n) ((iU _).mono interior_subset)
  have ex (n) : ∃ g : Y → X, Measurable g ∧ ∀ x ∈ V n, g (f x) = x := by
    obtain ⟨g,hg,e⟩ := (emb n).exists_measurable_extend measurable_subtype_coe (fun _ => ‹Nonempty X›)
    exact ⟨g,hg,fun x hx => congrFun e ⟨x,hx⟩⟩
  choose g mg hg using ex
  have mK (n) : MeasurableSet (f '' V n) := by
    rw [←range_restrict]; exact (emb n).measurableSet_range
  have cov (y : Y) : ∃ n, y ∈ f '' V n := by
    obtain ⟨x,rfl⟩ := onto y
    have m : x ∈ ⋃ x ∈ range c, interior (U x) := hC ▸ mem_univ _
    rw [biUnion_range] at m
    obtain ⟨n,hn⟩ := mem_iUnion.mp m
    exact ⟨n,x,hn,rfl⟩
  classical
  let N : Y → ℕ := fun y => Nat.find (cov y)
  have mN : Measurable N := measurable_find cov mK
  refine ⟨fun y => g (N y) y,?_,fun y => ?_⟩
  · have h : Measurable (fun p : Y × ℕ => g p.2 p.1) := measurable_from_prod_countable fun n => mg n
    exact h.comp (measurable_id.prodMk mN)
  · obtain ⟨x,hx,e⟩ := Nat.find_spec (cov y)
    change f (g (N y) y) = y
    have k := hg (N y) x hx
    rw [e] at k
    rw [k,e]

variable (u : UpperUniformization)

def coverMap (z : ℍ) : KleinCurve := u.p z

theorem coverMap_continuous : Continuous (coverMap u) :=
  (upper_continuous u).comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

theorem coverMap_onto : Function.Surjective (coverMap u) := by
  intro p
  obtain ⟨x,rfl⟩ := onto u.data.edge p
  have h := pos_in x
  exact ⟨lifted h,(u.data.disk.reads _ h).symm⟩

/-- A matrix displaces every point by an amount controlled by its trace. -/
theorem displacement (g : SL(2,ℝ)) (z : ℍ) : (g.val 0 0+g.val 1 1)^2/2 ≤ cosh (dist z (g • z))+1 := by
  have hy := z.im_pos
  have n := frac_den g z.im_pos
  have m := norm_pos_iff.mpr n
  have det := g.property
  rw [Matrix.det_fin_two] at det
  have hw : ((g • z : ℍ) : ℂ) = realFrac g.val z := act_frac g z
  have him : (g • z).im = z.im/‖((g.val 1 0 : ℝ):ℂ)*z+(g.val 1 1 : ℝ)‖^2 := by
    change ((g • z : ℍ) : ℂ).im = _; rw [hw,frac_im]; rfl
  have hd : dist (z:ℂ) ((g • z : ℍ) : ℂ)*‖((g.val 1 0 : ℝ):ℂ)*z+(g.val 1 1 : ℝ)‖ =
      ‖(g.val 1 0 : ℂ)*(z:ℂ)^2+((g.val 1 1:ℂ)-g.val 0 0)*z-g.val 0 1‖ := by
    rw [hw,Complex.dist_eq,←norm_mul,realFrac,sub_mul,div_mul_cancel₀ _ n]
    congr 1; ring
  have key : ‖(g.val 1 0 : ℂ)*(z:ℂ)^2+((g.val 1 1:ℂ)-g.val 0 0)*z-g.val 0 1‖^2+4*z.im^2 =
      (g.val 1 0*(z.re^2+z.im^2)+(g.val 1 1-g.val 0 0)*z.re-g.val 0 1)^2+(g.val 0 0+g.val 1 1)^2*z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
    linear_combination -4*z.im^2*det
  rw [UpperHalfPlane.cosh_dist,him]
  set D := ‖((g.val 1 0 : ℝ):ℂ)*z+(g.val 1 1 : ℝ)‖
  have e : dist (z:ℂ) ((g • z : ℍ) : ℂ)^2/(2*z.im*(z.im/D^2)) =
      (dist (z:ℂ) ((g • z : ℍ) : ℂ)*D)^2/(2*z.im^2) := by field_simp; ring
  rw [e,hd]
  have q : (g.val 0 0+g.val 1 1)^2/2 = ((g.val 0 0+g.val 1 1)^2*z.im^2)/(2*z.im^2) := by field_simp; ring
  rw [q,show 1+‖(g.val 1 0 : ℂ)*(z:ℂ)^2+((g.val 1 1:ℂ)-g.val 0 0)*z-g.val 0 1‖^2/(2*z.im^2)+1 =
    (‖(g.val 1 0 : ℂ)*(z:ℂ)^2+((g.val 1 1:ℂ)-g.val 0 0)*z-g.val 0 1‖^2+4*z.im^2)/(2*z.im^2) by field_simp; ring,key]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Points with the same image are equal or far apart. -/
theorem coverMap_apart {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) {z w : ℍ}
    (e : coverMap u z = coverMap u w) (d : dist z w < 1) : z = w := by
  obtain ⟨m,hm,k⟩ := (u.exact_periods z.im_pos w.im_pos).mp e
  rw [KSV.same] at hm
  let g : SL(2,ℝ) := ⟨m,hm.1⟩
  have gz : g • z = w := UpperHalfPlane.ext ((act_frac g z).trans k)
  have h : g ∈ signed := Or.inl hm
  rcases signed_trace ref h with (r|r)|r
  · rw [←gz,r,one_smul]
  · rw [←gz,r,neg_act,one_smul]
  · exfalso
    have k := displacement g z
    rw [gz] at k
    have c1 : cosh (dist z w) ≤ cosh 1 := by
      apply cosh_le_cosh.mpr; rw [abs_of_nonneg dist_nonneg,abs_one]; exact d.le
    have c2 : cosh 1 ≤ cosh (L/2) := by
      apply cosh_le_cosh.mpr
      have := ref.bounds.1
      rw [abs_one,abs_of_nonneg (by linarith)]; linarith
    have c3 := one_lt_cosh.mpr (one_ne_zero : (1:ℝ) ≠ 0)
    change 2*cosh (L/2) ≤ |g.val 0 0+g.val 1 1| at r
    have sq : (2*cosh (L/2))^2 ≤ (g.val 0 0+g.val 1 1)^2 := by
      rw [←sq_abs (g.val 0 0+g.val 1 1)]
      exact pow_le_pow_left₀ (by positivity) r 2
    nlinarith

theorem coverMap_injective {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) (z : ℍ) :
    ∃ U ∈ 𝓝 z, InjOn (coverMap u) U := by
  refine ⟨Metric.ball z (1/2),Metric.ball_mem_nhds _ (by norm_num),fun x hx y hy e => ?_⟩
  refine coverMap_apart u ref e ?_
  have a := dist_triangle_right x y z
  rw [Metric.mem_ball] at hx hy
  linarith

instance : SecondCountableTopology KleinCurve := by
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- A measurable choice of a point over each point of the quartic. -/
theorem lift_section {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) :
    ∃ σ : KleinCurve → ℍ, Measurable (fun p => (σ p : ℂ)) ∧ ∀ p, coverMap u (σ p) = p := by
  letI : MeasurableSpace ℍ := borel ℍ
  letI : BorelSpace ℍ := ⟨rfl⟩
  haveI : PolishSpace ℍ := (isOpen_lt continuous_const Complex.continuous_im : IsOpen {w : ℂ | 0 < w.im}).polishSpace
  obtain ⟨σ,m,h⟩ := measurable_section (coverMap_continuous u) (coverMap_onto u) (coverMap_injective u ref)
  exact ⟨σ,UpperHalfPlane.continuous_coe.measurable.comp m,h⟩

#print axioms lift_section
end
end Klein.Core.Cylinder
