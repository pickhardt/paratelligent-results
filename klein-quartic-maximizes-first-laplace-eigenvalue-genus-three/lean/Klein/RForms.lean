import RFormDef

/-! A differential in centered disk frames determines a section of weight
one on the cone. Products with the three canonical forms have weight two
and descend across all seams. Dividing by any nonzero coordinate proves
holomorphy at each point, including the three coordinate vertices. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets CyclicCover Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

open MeasureTheory ComplexTest
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}


namespace DifferentialForm
variable {b : Disks d} (f : DifferentialForm b)

def product (i : Fin 3) : harmonicSpace d := by
  refine ⟨fun x => bel (d.orientation x) (f.value x * b.forms.v x i), ?_, ?_⟩
  · have cc : Continuous (fun e : Bool => (bel e).toContinuousLinearEquiv.toContinuousLinearMap) :=
      continuous_of_discreteTopology
    exact (cc.comp b.forms.orientation).clm_apply (f.continuous.mul (b.forms.continuous i))
  · intro x
    refine ⟨fun z => f.localValue x z * b.forms.localForm x i z,
      (f.hol x).mul (b.forms.holo x i),?_⟩
    intro z hz
    rw [read_bel,direct_mul,f.change x z hz,b.forms.change x z hz i,← b.forms.square x z hz]
    ring

theorem reads (i : Fin 3) (x : S) :
    readField (f.product i) x = f.value x * b.forms.v x i := by
  change bel (d.orientation x) (bel (d.orientation x) _) = _
  cases e : d.orientation x <;> simp [bel,direct_value]

def lift (p : Triple) : ℂ := by
  classical
  exact if h : Cone p then (b.lifts p h).choose.2 * f.value (b.lifts p h).choose.1 else 0

variable (seam : Meets b)

include seam in
theorem component (p : Triple) (h : Cone p) (i : Fin 3) :
    f.lift p * p i = b.descend (f.product i) p := by
  classical
  let z := (b.lifts p h).choose
  have hz : z.2 ≠ 0 ∧ p = z.2 • b.forms.v z.1 := (b.lifts p h).choose_spec
  rw [lift,dif_pos h]
  change z.2 * f.value z.1 * p i = _
  rw [hz.2,b.value seam _ _ _ hz.1,f.reads,Pi.smul_apply,smul_eq_mul]
  ring

private theorem some_index {p : Triple} (h : Cone p) : ∃ i, p i ≠ 0 := by
  by_contra! no
  exact h.1 (funext no)

include seam in
theorem on_fiber (x : S) (c : ℂ) (hc : c ≠ 0) :
    f.lift (c • b.forms.v x) = c * f.value x := by
  have h : Cone (c • b.forms.v x) :=
    ⟨smul_ne_zero hc (b.vertex x).1,by rw [klein_smul,(b.vertex x).2,mul_zero]⟩
  obtain ⟨i,hi⟩ := some_index h
  apply mul_right_cancel₀ hi
  rw [f.component seam _ h,b.value seam _ _ _ hc,f.reads,Pi.smul_apply,smul_eq_mul]
  ring

include seam in
theorem lift_section : ConeSection Cone 1 f.lift where
  scale p h c hc := by
    obtain ⟨⟨x,r⟩,hr,e⟩ := b.lifts p h
    change p = r • b.forms.v x at e
    rw [e,smul_smul,f.on_fiber seam _ _ (mul_ne_zero hc hr),
      f.on_fiber seam _ _ hr,pow_one,mul_assoc]
  hol g hg cg := by
    obtain ⟨i,hi⟩ := some_index cg.self_of_nhds
    have h := (b.section_on_cone seam (f.product i)).hol g hg cg
    refine (h.fun_div (hg i) hi).congr ?_
    filter_upwards [cg,(hg i).continuousAt.eventually_ne hi] with t ht ne
    exact (div_eq_iff ne).mpr (f.component seam _ ht i).symm

variable [CompactSpace S]

theorem lift_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Cone p → ‖f.lift p‖ ≤ C * size p := by
  classical
  let g (x : S) := ‖f.value x‖ / size (b.forms.v x)
  have cm : Continuous (fun x => size (b.forms.v x)) :=
    (b.forms.continuous 0).norm.max ((b.forms.continuous 1).norm.max (b.forms.continuous 2).norm)
  have cg : Continuous g := f.continuous.norm.div cm (fun x => (pos (b.vertex x)).ne')
  obtain ⟨x,_,_,_⟩ := b.covers ![1,0,0] (by intro e;simpa using congrFun e 0) (by simp [klein])
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ _⟩ cg.continuousOn
  refine ⟨g a,div_nonneg (norm_nonneg _) (pos (b.vertex a)).le,?_⟩
  intro p hp
  let z := (b.lifts p hp).choose
  have e : p = z.2 • b.forms.v z.1 := (b.lifts p hp).choose_spec.2
  have v : ‖f.value z.1‖ ≤ g a * size (b.forms.v z.1) :=
    (div_le_iff₀ (pos (b.vertex z.1))).mp (ha (Set.mem_univ z.1))
  have eq : size (z.2 • b.forms.v z.1) = ‖z.2‖ * size (b.forms.v z.1) := by
    simp [size,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg z.2)]
  rw [lift,dif_pos hp]
  change ‖z.2 * f.value z.1‖ ≤ _
  rw [e,norm_mul,eq,mul_left_comm (g a)]
  exact mul_le_mul_of_nonneg_left v (norm_nonneg _)

include seam in
theorem linear : ∃ c : Triple, ∀ x, f.value x = ∑ i, c i * b.forms.v x i := by
  obtain ⟨c,h⟩ := linear_on_cone f.lift (f.lift_section seam) f.lift_bound
  refine ⟨c,fun x => ?_⟩
  have e := f.on_fiber seam x 1 one_ne_zero
  rw [one_smul,one_mul] at e
  exact e.symm.trans (h _ (b.vertex x))

#print axioms linear
end DifferentialForm
end
end Klein.Stability.Tiles.Triangulation
