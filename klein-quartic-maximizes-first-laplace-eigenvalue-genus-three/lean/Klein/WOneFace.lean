import WGauss

/-! Gauss on the labelled cut surface follows by summing a single
triangle formula. For each wall the reflected bright labels exhaust
the dark labels, giving exactly the two outward fluxes on each bank. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Hurwitz Klein.Column
open scoped RealInnerProductSpace Topology ENat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000

def ChamberGauss : Prop := ∀ F : Bool → ℂ → ℝ,
  (∀ j z, ‖z‖ < 1 → ContDiffAt ℝ 1 (F j) z) →
  (∫ z : sector, divAt F z.val ∂faceArea) =
    ∑ s : Wall, ∫ y in Atlas.interval, Atlas.density s y * normalAt F s y


private theorem grad_continuous {f : ℂ → ℝ} (hf : ∀ z, ‖z‖ < 1 → ContDiffAt ℝ 1 f z)
    (j : Bool) : Continuous (fun z : sector => rgradient f z.val j) := by
  have c : Continuous (fun z : sector => fderiv ℝ f z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have d : ContDiffAt ℝ 0 (fderiv ℝ f) z.val :=
      (hf _ z.property.1).fderiv_right (by norm_num)
    exact d.continuousAt.comp continuous_subtype_val.continuousAt
  have e : (fun z : sector => rpartialLine j f z.val) =
      fun z : sector => fderiv ℝ f z.val (Jet.direction j) := by
    funext z
    exact (((hf _ z.property.1).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (Jet.affine z.val (Jet.direction j)) (by simp)).deriv
  unfold rgradient
  apply Continuous.mul
  · unfold factor;fun_prop
  · rw [e]
    exact c.clm_apply continuous_const


private theorem div_continuous (F : VF)
    (h : ∀ i j z, ‖z‖ < 1 → ContDiffAt ℝ 1 (F i j) z) :
    Continuous (fun p : Faces => divAt (F p.1) p.2.val) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  have k (j : Bool) : Continuous (fun z : sector => F i j z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h i j _ z.property.1).continuousAt.comp continuous_subtype_val.continuousAt
  exact (((grad_continuous (h i false) false).add (grad_continuous (h i true) true)).add
    ((Complex.continuous_re.comp continuous_subtype_val).mul (k false))).add
      ((Complex.continuous_im.comp continuous_subtype_val).mul (k true))

private theorem normal_continuous {F : Bool → ℂ → ℝ}
    (h : ∀ j z, ‖z‖ < 1 → ContDiffAt ℝ 1 (F j) z) (s : Wall) :
    Continuous (fun y : Atlas.interval => normalAt F s y.val) := by
  have pc : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  have nc : Continuous (Radial.outward s) := by
    have c : Continuous (dir s) := by
      unfold dir
      fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
        Slice.arc,Slice.spiral] <;> fun_prop
    unfold Radial.outward
    split_ifs
    · exact c
    · exact c.neg
  have k (j : Bool) : Continuous (fun y : Atlas.interval => F j (pt s y.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have a : ‖pt s y.val‖ < 1 := (Atlas.radius _ _ (abs_le.mpr y.property)).trans_lt (by norm_num)
    exact (h j _ a).continuousAt.comp (f:=fun y : Atlas.interval => pt s y.val)
      (pc.comp continuous_subtype_val).continuousAt
  have c := nc.comp (continuous_subtype_val (p:=fun x => x ∈ Atlas.interval))
  exact ((k false).mul (Complex.continuous_re.comp c)).add
    ((k true).mul (Complex.continuous_im.comp c))

/-- Extend each normal component by holding the two endpoint values
fixed. The global extension is used only to apply the arclength formula. -/
private theorem arc_on (g : Atlas.Bank → ℝ → ℝ)
    (h : ∀ e, Continuous (fun t : Atlas.interval => g e t.val)) :
    (∫ p : Sides, g p.1 p.2.val ∂ν) =
      ∑ e : Atlas.Bank, ∫ t in Atlas.interval, Atlas.density e.1 t * g e t := by
  have b : (-1:ℝ) ≤ 1 := by norm_num
  let clip := Set.projIcc (-1:ℝ) 1 b
  have c : Continuous clip := by
    unfold clip Set.projIcc
    fun_prop
  let G : Atlas.Bank → ℝ → ℝ := fun e t => g e (clip t).val
  have eq (e : Atlas.Bank) (t : ℝ) (ht : t ∈ Atlas.interval) : G e t = g e t := by
    unfold G clip
    rw [Set.projIcc_of_mem b ht]
  calc
    _ = ∫ p : Sides, G p.1 p.2.val ∂ν := integral_congr_ae
      (Filter.Eventually.of_forall fun p => (eq p.1 _ p.2.property).symm)
    _ = _ := by
      rw [arclength G (fun e => (h e).comp c)]
      refine Finset.sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_Icc ?_
      intro t ht
      exact congrArg (Atlas.density e.1 t * ·) (eq e t ht)

private theorem sum_ports (a : Face → Wall → ℝ) :
    (∑ i : Face, ∑ s : Wall, a i s) =
    (∑ e : Atlas.Bank, a e.2.val e.1) +
    (∑ e : Atlas.Bank, a (opposite e.1 e.2).val e.1) := by
  rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have k := Equiv.sum_comp (opposite s) (fun i : Dark => a i.val s)
  change (∑ i : Face, a i s) = (∑ i : Bright, a i.val s) +
    (∑ i : Bright, a (opposite s i).val s)
  rw [k]
  exact (Fintype.sum_subtype_add_sum_subtype (fun i : Face => (Atlas.rep i).sign = true)
    (fun i => a i s)).symm

theorem ChamberGauss.all (a : ChamberGauss) : Gauss := by
  intro F h
  have i : Integrable (fun p : Faces => divAt (F p.1) p.2.val) (Measure.count.prod faceArea) :=
    (div_continuous F h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have k (b : Bool) : Integrable (fun p : Sides => flow F p b) ν := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    apply continuous_prod_of_discrete_left.mpr
    intro e
    exact normal_continuous (h (if b then reflect false e.1 e.2.val else e.2.val)) e.1
  rw [μ,integral_prod _ i,integral_count,integral_add (k false) (k true)]
  let A (i : Face) (s : Wall) := ∫ y in Atlas.interval, Atlas.density s y * normalAt (F i) s y
  calc
    _ = ∑ j : Face, ∑ s : Wall, A j s := Finset.sum_congr rfl fun j _ => a (F j) (h j)
    _ = _ := by
      rw [sum_ports]
      exact congrArg₂ (· + ·)
        (arc_on (fun e => normalAt (F e.2.val) e.1)
          (fun e => normal_continuous (h _) e.1)).symm
        (arc_on (fun e => normalAt (F (opposite e.1 e.2).val) e.1)
          (fun e => normal_continuous (h _) e.1)).symm

#print axioms ChamberGauss.all
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
