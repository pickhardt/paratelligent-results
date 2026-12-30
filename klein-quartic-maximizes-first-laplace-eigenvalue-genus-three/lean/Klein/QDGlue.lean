import QCenter

/-! A harmonic field descends across the cut. The two disks around
different lifts of one point must have common representatives approaching
their centers. Ratios of fields then have matching limits even when the
tile orientation and local frame jump. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

def readField (q : harmonicSpace d) (x : S) := bel (d.orientation x) (q.val x)

def Meets (b : Disks d) := ∀ x y, SamePoint (b.p x) (b.p y) →
  ∃ s t : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ n, d.pt x (s n) = d.pt y (t n)

open _root_.Metric

theorem readField_holo (q : harmonicSpace d) (x : S) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∀ z, ‖z‖ < 1 → readField q (d.pt x z) = direct (d.orientation x) (d.factor x z * f z) := by
  obtain ⟨f,hf,ef⟩ := q.property.2 x
  refine ⟨f,hf,fun z hz => ?_⟩
  rw [← ef z hz,readField,bel,direct_value,Trivialization.read,direct_value]
  cases d.orientation x <;> cases d.orientation (d.pt x z) <;> simp

private theorem readField_local (q : harmonicSpace d) (x : S) :
    ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = readField q x ∧
      ∀ᶠ z in 𝓝 (0:ℂ), readField q (d.pt x z) = direct (d.orientation x) (d.factor x z) * f z := by
  obtain ⟨f,hf,ef⟩ := readField_holo q x
  refine ⟨fun z => direct (d.orientation x) (f z),?_,?_,?_⟩
  · exact (direct (d.orientation x)).toContinuousLinearEquiv.continuous.continuousAt.comp
      (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simp)))
  · simpa [Trivialization.factor,d.center,d.identity] using (ef 0 (by norm_num)).symm
  · filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z hz
    rw [ef z (by simpa using hz),direct_mul]

theorem readField_ratio (q r : harmonicSpace d) (x : S) (hr : readField r x ≠ 0) :
    Tendsto (fun z => readField q (d.pt x z) / readField r (d.pt x z))
      (𝓝 (0:ℂ)) (𝓝 (readField q x / readField r x)) := by
  obtain ⟨f,hf,uf,ef⟩ := readField_local q x
  obtain ⟨g,hg,ug,eg⟩ := readField_local r x
  rw [← uf,← ug]
  apply (hf.tendsto.div hg.tendsto (ug ▸ hr)).congr'
  filter_upwards [ef,eg,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z eq er hz
  have hu : ‖z‖ < 1 := by simpa using hz
  have hp : d.phase x z ≠ 0 := norm_ne_zero_iff.mp (by rw [d.unit x z hu];norm_num)
  have h : (1 - ‖z‖^2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg z]
  have ne : direct (d.orientation x) (d.factor x z) ≠ 0 := by
    simpa only [map_ne_zero_iff _ (direct _).injective] using
      (show d.factor x z ≠ 0 from mul_ne_zero hp (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ h)))
  rw [eq,er,mul_div_mul_left _ _ ne,Pi.div_apply]

theorem Meets.ratios {b : Disks d} (m : Meets b) (q r : harmonicSpace d) (x y : S)
    (e : SamePoint (b.p x) (b.p y)) (hx : readField r x ≠ 0) (hy : readField r y ≠ 0) :
    readField q x / readField r x = readField q y / readField r y := by
  obtain ⟨s,t,hs,ht,h⟩ := m x y e
  apply tendsto_nhds_unique ((readField_ratio q r x hx).comp hs)
  apply ((readField_ratio q r y hy).comp ht).congr'
  exact Eventually.of_forall (fun n => by simp only [Function.comp_apply,h n])

private theorem square_field (u : OneForms d) (i : Fin 3) :
    ∃ r : harmonicSpace d, ∀ x, readField r x = u.v x i ^ 2 := by
  refine ⟨u.field (⟨i.val,by omega⟩,false),fun x => ?_⟩
  have e : mono ⟨i.val,by omega⟩ = (i,i) := by fin_cases i <;> rfl
  simp only [readField,OneForms.field,asField,tag,if_false,Bool.false_eq_true,one_mul,
    productAt,e,bel,direct_value]
  cases d.orientation x <;> simp [pow_two]

theorem Disks.agree (b : Disks d) (m : Meets b) (q : harmonicSpace d)
    (x y : S) (c : ℂ) (hc : c ≠ 0) (e : b.forms.v x = c • b.forms.v y) :
    readField q x = c^2 * readField q y := by
  have xy : SamePoint (b.p x) (b.p y) := by
    have hx := (b.frame x).nonzero
    have hy := (b.frame y).nonzero
    refine ⟨(c * residue (b.p y) (b.v y)) / residue (b.p x) (b.v x),
      div_ne_zero (mul_ne_zero hc hy) hx,?_⟩
    change residue (b.p x) (b.v x) • b.p x = c • residue (b.p y) (b.v y) • b.p y at e
    rw [smul_smul] at e
    rw [div_eq_inv_mul,← smul_smul,← e,inv_smul_smul₀ hx]
  obtain ⟨i,hi⟩ : ∃ i, b.forms.v y i ≠ 0 := by
    by_contra! no
    exact (b.frame y).basepoint (funext no)
  obtain ⟨r,hr⟩ := square_field b.forms i
  have hy : readField r y ≠ 0 := by rw [hr];exact pow_ne_zero _ hi
  have ex : readField r x = c^2 * readField r y := by
    rw [hr,e,Pi.smul_apply,smul_eq_mul,mul_pow,hr]
  have hx : readField r x ≠ 0 := by rw [ex];exact mul_ne_zero (pow_ne_zero _ hc) hy
  have u := (div_eq_div_iff hx hy).mp (m.ratios q r x y xy hx hy)
  rw [ex] at u
  apply mul_right_cancel₀ hy
  linear_combination u

#print axioms Disks.agree
end
end Klein.Stability.Tiles.Triangulation
