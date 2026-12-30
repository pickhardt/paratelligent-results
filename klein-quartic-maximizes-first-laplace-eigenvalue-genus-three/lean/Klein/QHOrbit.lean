import QTransport

/-! Reflection induction lifts the three side maps from diameters to
the entire projective action. Representatives may then be changed by
pointwise projective equality on the Klein quartic. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open Symmetry.Projective (enumeration item_inj named)
open Symmetry.Fano (E0 reflection_induction)
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ} {b : Disks d}

private theorem chain {p q r : Triple} (u : SamePoint p q) (v : SamePoint q r) :
    SamePoint p r := by
  obtain ⟨s,hs,h⟩ := u
  obtain ⟨t,ht,k⟩ := v
  exact ⟨s*t,mul_ne_zero hs ht,by rw [h,k,smul_smul]⟩

private theorem extend {p q : Triple} (A : M) (e : Bool) (u : SamePoint p q) :
    SamePoint (paint A (orientTriple e p)) (paint A (orientTriple e q)) := by
  obtain ⟨s,hs,h⟩ := u
  have t : orientTriple e p = direct e s • orientTriple e q := by
    funext i
    simp only [h,orientTriple,Pi.smul_apply,smul_eq_mul,direct_mul]
  refine ⟨direct e s,?_,by rw [t,paint_smul]⟩
  exact fun z => hs ((direct e).injective (z.trans (map_zero _).symm))

theorem Carries.compose {i j k : Symmetry.G} {A B : M}
    (hi : Carries a b i A) (hj : Carries a b j B)
    (e : (item i).times (item j) = item k) :
    Carries a b k (WallAction.combine A B (item i).sign) := by
  intro x
  filter_upwards [hi (a.move slides j x),hj x] with t hi' hj'
  rw [a.move_times i j k e,← e,times_sign,← WallAction.compose]
  exact chain hi' (extend A _ hj')

namespace Sides
variable (r : Sides a b)
include r in
theorem orbit (k : Symmetry.G) : ∃ A : M, Carries a b k A := by
  have e : ∃ A : M, ∀ i, item i = item k → Carries a b i A := by
    refine reflection_induction (fun g => ∃ A : M, ∀ i, item i = g → Carries a b i A)
      ?_ ?_ _ (named k)
    · refine ⟨one,?_⟩
      intro i hi x
      have p : item 0 = E0 := by rw [enumeration];rfl
      have eq := item_inj (hi.trans p.symm)
      subst i
      refine Filter.Eventually.of_forall fun t => ⟨1,one_ne_zero,?_⟩
      rw [a.move_one,p,one_smul]
      funext j
      simp [paint,one,orientTriple,direct_value,show E0.sign = true by decide]
    · rintro w y hy ⟨B',hB⟩
      obtain ⟨i,hi⟩ := labelled_element (Tiles.Atlas.wall w)
      obtain ⟨j,hj⟩ := labelled_element hy
      refine ⟨WallAction.combine (r.side w) B' (item i).sign,?_⟩
      intro l hl
      exact (r.maps w i hi).compose (hB j hj) (by rw [hi,hj,hl])
  exact ⟨e.choose,e.choose_spec k rfl⟩
end Sides

theorem Carries.replace {k : Symmetry.G} {A : M} (h : Carries a b k A)
    (hs : (item k).sign = true) (f : Automorphism)
    (eq : ∀ p : Triple, p ≠ 0 → klein p = 0 → SamePoint (paint A p) (paint f.A p)) :
    Carries a b k f.A := by
  intro x
  have o : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (t:ℂ) ∈ _root_.Metric.ball (0:ℂ) 1 := by
    filter_upwards [_root_.Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1 by norm_num)] with t ht
    simpa only [_root_.Metric.mem_ball,dist_zero_right,Complex.norm_real] using ht
  filter_upwards [h x,o] with t ht he
  have j := turned (b.jet x he) (d.orientation x)
  rw [hs] at ht ⊢
  exact chain ht (eq _ j.ne j.curve)

#print axioms Sides.orbit
#print axioms Carries.replace
end
end Klein.Stability.Tiles.Triangulation
