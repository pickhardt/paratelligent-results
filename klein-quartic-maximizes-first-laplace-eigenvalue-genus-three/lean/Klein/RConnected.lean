import RLinear
import RQuotBase

/-! A clopen subset of the projective curve cuts out a degree-one
section by restricting a coordinate and extending by zero. Rigidity
of degree-one sections rules out every nontrivial such subset. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

open Filter Jets CyclicCover
namespace Components
variable {U : Set KleinCurve}

def point : {p : Triple // Cone p} → KleinCurve := fun p => ofCone p.val p.property

theorem in_chart (o : IsOpen U) (f : ℂ → Triple) (h : ∀ i, Hol (fun t => f t i))
    (hf : ∀ᶠ t in 𝓝 (0:ℂ), Cone (f t)) (e : ofCone (f 0) hf.self_of_nhds ∈ U) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ h : Cone (f t), ofCone (f t) h ∈ U := by
  have c : Continuous point := continuous_ofCone (f := fun p : {p : Triple // Cone p} => p.val)
    (fun i => (continuous_apply i).comp continuous_subtype_val) (fun p => p.property)
  obtain ⟨T,oT,eT⟩ := isOpen_induced_iff.mp (o.preimage c)
  have z : f 0 ∈ T := by
    change (⟨f 0,hf.self_of_nhds⟩ : {p : Triple // Cone p}) ∈ Subtype.val ⁻¹' T
    rw [eT]; exact e
  have cf : ContinuousAt f 0 := continuousAt_pi.mpr (fun i => (h i).continuousAt)
  filter_upwards [cf.preimage_mem_nhds (oT.mem_nhds z)] with t ht
  intro r
  change (⟨f t,r⟩ : {p : Triple // Cone p}) ∈ point ⁻¹' U
  rw [←eT]
  exact ht

open Classical in
def mask (U : Set KleinCurve) (i : Fin 3) (p : Triple) :=
  if h : Cone p then if ofCone p h ∈ U then p i else 0 else 0

open Classical in
theorem mask_section (ho : IsClopen U) (i : Fin 3) :
    ConeSection Cone 1 (mask U i) := by
  constructor
  · intro p hp c hc
    have s : Cone (c • p) := ⟨smul_ne_zero hc hp.1,by rw [klein_smul,hp.2,mul_zero]⟩
    have e : ofCone (c • p) s = ofCone p hp := (ofCone_eq _ _).mpr ⟨c,hc,rfl⟩
    simp only [mask,dif_pos s,dif_pos hp,e,Pi.smul_apply,smul_eq_mul,pow_one]
    split <;> simp
  · intro f h hf
    by_cases e : ofCone (f 0) hf.self_of_nhds ∈ U
    · apply (h i).congr
      filter_upwards [hf,in_chart ho.isOpen f h hf e] with t ht he
      simp [mask,ht,he ht]
    · apply (analyticAt_const (v:=(0:ℂ))).congr
      filter_upwards [hf,in_chart ho.compl.isOpen f h hf e] with t ht he
      have a : ofCone (f t) ht ∉ U := he ht
      simp [mask,ht,a]

def unitPoint (i j : Fin 3) : ℂ := if i=j then 1 else 0

theorem vertex (i : Fin 3) : Cone (unitPoint i) := by
  refine ⟨fun e => ?_,?_⟩
  · simpa [unitPoint] using congrFun e i
  · fin_cases i <;> simp +decide [klein,unitPoint]

open Classical in
theorem diagonal (ho : IsClopen U) (i : Fin 3) (p : Triple) (hp : Cone p) :
    mask U i p = mask U i (unitPoint i) * p i := by
  have bound : ∀ q, Cone q → ‖mask U i q‖ ≤ 1 * size q := by
    intro q hq
    simp only [mask,dif_pos hq,one_mul]
    split
    · fin_cases i <;> simp [size]
    · rw [norm_zero];exact (CyclicCover.pos hq).le
  obtain ⟨c,eq⟩ := linear_on_cone _ (mask_section ho i) ⟨1,zero_le_one,bound⟩
  have col (j) : mask U i (unitPoint j) = c j := by
    rw [eq _ (vertex j)]
    simp [unitPoint,mul_ite]
  rw [eq p hp,sum_eq_single i,← col]
  · intro j _ ne
    rw [←col]
    simp [mask,vertex,unitPoint,ne]
  · simp

theorem contains (ho : IsClopen U) (e : U.Nonempty)
    (z : Triple) (hz : Cone z) (full : ∀ i, z i ≠ 0) : ofCone z hz ∈ U := by
  classical
  obtain ⟨⟨A,p,hp,rfl⟩,v⟩ := e
  change ofCone p hp ∈ U at v
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! n
    exact hp.1 (funext n)
  have eq : mask U i (unitPoint i) ≠ 0 := by
    intro h
    have k := diagonal ho i p hp
    rw [h,zero_mul] at k
    simp [mask,hp,v,hi] at k
  by_contra hn
  have t := diagonal ho i z hz
  have zg : mask U i z = 0 := by simp [mask,hz,hn]
  exact mul_ne_zero eq (full i) (t.symm.trans zg)

theorem whole (ho : IsClopen U) (e : U.Nonempty) : U = Set.univ := by
  have h := sheet (u := 1) one_ne_zero (by norm_num)
  have a : ∀ i, (![1,root 1,third 1 (root 1)] : Triple) i ≠ 0 := by
    intro i;fin_cases i;exact one_ne_zero;exact h.first;exact h.last
  refine Set.eq_univ_of_forall (fun y => ?_)
  by_contra w
  exact contains ho.compl ⟨y,w⟩ _ h.lies a (contains ho e _ h.lies a)

#print axioms whole
end Components
end
end Klein.Stability.Tiles.Triangulation
