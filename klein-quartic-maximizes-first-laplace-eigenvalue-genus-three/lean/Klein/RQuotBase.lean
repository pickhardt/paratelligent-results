import QDDescend

/-! A point of the plane quartic is represented by its Hermitian line
projector. This embeds the projective image in a Hausdorff matrix space,
without a continuous choice of homogeneous coordinates. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

def weight (p : Triple) := ((∑ j, Complex.normSq (p j) : ℝ) : ℂ)

theorem weight_ne (p : Triple) (n : p ≠ 0) : weight p ≠ 0 := by
  obtain ⟨i,h⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact n (funext h)
  exact Complex.ofReal_ne_zero.mpr (sum_pos' (fun j _ => Complex.normSq_nonneg (p j))
    ⟨i,mem_univ _,Complex.normSq_pos.mpr h⟩).ne'

theorem weight_smul (p : Triple) (c : ℂ) :
    weight (c • p) = (c * conj c) * weight p := by
  simp [weight,map_mul,Complex.mul_conj,mul_sum]

def projector (p : Triple) : M := fun i j => p i * conj (p j) / weight p

theorem projector_smul (p : Triple) {c : ℂ} (hc : c ≠ 0) :
    projector (c • p) = projector p := by
  have n : c * conj c ≠ 0 := mul_ne_zero hc ((map_ne_zero _).mpr hc)
  funext i j
  simp only [projector,weight_smul,Pi.smul_apply,smul_eq_mul,map_mul]
  rw [show c * p i * (conj c * conj (p j)) = c * conj c * (p i * conj (p j)) by ring,
    mul_div_mul_left _ _ n]

theorem projector_range (p q : Triple) :
    paint (projector p) q = ((∑ j, conj (p j) * q j) / weight p) • p := by
  funext i
  simp only [paint,projector,Pi.smul_apply,smul_eq_mul,sum_div,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem projector_fix (p : Triple) (n : p ≠ 0) :
    paint (projector p) p = p := by
  have eq : (∑ j, conj (p j) * p j) = weight p := by
    simp [weight,mul_comm _ (p _),Complex.mul_conj]
  rw [projector_range,eq,div_self (weight_ne p n),one_smul]

theorem projector_eq {p q : Triple} (np : p ≠ 0) : projector p = projector q ↔ SamePoint p q := by
  constructor
  · intro e
    have v := (projector_fix p np).symm
    rw [e,projector_range] at v
    refine ⟨_,?_,v⟩
    intro h
    exact np (by rw [h,zero_smul] at v;exact v)
  · rintro ⟨c,hc,rfl⟩
    exact projector_smul q hc

abbrev KleinCurve := {A : M // ∃ p, Cone p ∧ A = projector p}

def ofCone (p : Triple) (h : Cone p) : KleinCurve := ⟨projector p,p,h,rfl⟩

theorem ofCone_eq {p q : Triple} (hp : Cone p) (hq : Cone q) :
    ofCone p hp = ofCone q hq ↔ SamePoint p q :=
  Subtype.ext_iff.trans (projector_eq hp.1)

theorem continuous_ofCone {X : Type} [TopologicalSpace X] {f : X → Triple}
    (hf : ∀ i, Continuous (fun x => f x i)) (h : ∀ x, Cone (f x)) :
    Continuous (fun x => ofCone (f x) (h x)) := by
  have w : Continuous (fun x => weight (f x)) :=
    Complex.continuous_ofReal.comp (continuous_finset_sum _ (fun i _ =>
      Complex.continuous_normSq.comp (hf i)))
  have r : Continuous (fun x => projector (f x)) :=
    continuous_pi fun i => continuous_pi fun j =>
      ((hf i).mul (Complex.continuous_conj.comp (hf j))).div w (fun x => weight_ne _ (h x).1)
  exact r.subtype_mk _

#print axioms ofCone_eq
#print axioms continuous_ofCone
end
end Klein.Stability.Tiles.Triangulation
