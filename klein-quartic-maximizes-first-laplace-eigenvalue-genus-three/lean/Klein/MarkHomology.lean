import MarkStrip
namespace Klein.Mark
open Pf
set_option maxHeartbeats 2000000
variable {H : Type*} [AddCommGroup H]

/-- A sequence of twists in disjoint cuffs. The sign fixes our convention
for a positive twist. -/
def wound (B n : Matrix) (y : Nat → H) (t : Nat) : L → H
  | [] => y t
  | i::s => wound B n y t s - (n t i * B t i) • y i

/-- Realization on the homology of a surface after matching the pants,
before removing any relative multitwist. Each route has its own winding
integers. Only the individual homology classes are prescribed. -/
structure Homology (g c q : L) (A B : Matrix) (d : Nat → Int) (n : Matrix)
    (I : H →+ H →+ ℤ) (y : Nat → H) : Prop where
  signs : ∀ x ∈ g, Sign (d x)
  strip : ∀ i ∈ c, ∀ v ∈ q, ∀ w ∈ q, v ≠ w →
    cross v i = true → cross w i = true → Strands (n v i) (n w i)
  skew : ∀ u v, I u v = -I v u
  reference : ∀ t ∈ g, ∀ w ∈ g, I (y t) (y w) = B t w
  candidate : ∀ t ∈ g, ∀ w ∈ g,
    A t w = I (d t • wound B n y t c) (d w • wound B n y w c)

variable {g c q : L} {A B n : Matrix} {d : Nat → Int} {I : H →+ H →+ ℤ} {y : Nat → H}

theorem app_z (k : ℤ) (f : H →+ ℤ) (x : H) : (k • f) x = k • (f x) := by rfl

theorem orthogonal (b : Signed g B) (p : Paths g c q B) (dis : independent c = true)
    {i j : Nat} (hi : i ∈ c) (hj : j ∈ c) : B i j = 0 := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp dis i hi) j hj
  have ij : cross i j = false := by simpa using u
  simpa [ij] using b.support _ (p.cuffs hi) _ (p.cuffs hj)

theorem wound_cuff (b : Signed g B) (p : Paths g c q B) (dis : independent c = true)
    {i : Nat} (hi : i ∈ c) {s : L} (hs : s ⊆ c) : wound B n y i s = y i := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    obtain ⟨hj,h⟩ := List.cons_subset.mp hs
    simp [wound,ih h,orthogonal b p dis hi hj]

theorem unchanged (b : Signed g B) (p : Paths g c q B) (dis : independent c = true)
    (r : Homology g c q A B d n I y) {t i : Nat} (ht : t ∈ g) (hi : i ∈ c)
    {s : L} (hs : s ⊆ c) : I (wound B n y t s) (y i) = B t i := by
  induction s with
  | nil => exact r.reference _ ht _ (p.cuffs hi)
  | cons j s ih =>
    obtain ⟨hj,h⟩ := List.cons_subset.mp hs
    simp [wound,map_zsmul,app_z,ih h,r.reference _ (p.cuffs hj) _ (p.cuffs hi),orthogonal b p dis hj hi]

theorem windingFormula (b : Signed g B) (p : Paths g c q B) (dis : independent c = true)
    (r : Homology g c q A B d n I y) {t w : Nat} (ht : t ∈ g) (hw : w ∈ g)
    {s : L} (hs : s ⊆ c) : I (wound B n y t s) (wound B n y w s) =
      B t w + ((support s t).map (delta B n t w)).sum := by
  induction s with
  | nil => simp [wound,support,r.reference t ht w hw]
  | cons i s ih =>
    obtain ⟨hi,h⟩ := List.cons_subset.mp hs
    have z := r.reference _ (p.cuffs hi) _ (p.cuffs hi)
    rw [orthogonal b p dis hi hi] at z
    have e : I (y i) (wound B n y w s) = -B w i := by
      rw [r.skew,unchanged b p dis r hw hi h]
    simp only [wound,map_sub,map_zsmul,AddMonoidHom.sub_apply,app_z,Int.cast_id,
      zsmul_eq_mul,z,ih h,e,unchanged b p dis r ht hi h]
    by_cases ti : cross t i = true
    · simp [support,ti,delta]
      ring
    · have x := b.support t ht i (p.cuffs hi)
      rw [if_neg ti] at x
      simp [x,ti,support]

theorem Homology.relations (r : Homology g c q A B d n I y)
    (b : Signed g B) (p : Paths g c q B) (dis : independent c = true) :
    Relations g c q A B d n := by
  refine ⟨r.signs,?_,?_,?_⟩
  · exact fun i hi v hv w hw h vi wi => (r.strip i hi v hv w hw h vi wi).between
  · intro t ht i hi _
    rw [r.candidate t ht i (p.cuffs hi),wound_cuff b p dis hi (List.Subset.refl c)]
    simp only [map_zsmul,app_z,Int.cast_id,zsmul_eq_mul,
      unchanged b p dis r ht hi (List.Subset.refl c)]
    ring
  · intro t ht w hw
    have tg := (List.mem_filter.mp ht).1
    have wg := p.quads hw
    rw [r.candidate t tg w wg]
    simp only [map_zsmul,app_z,Int.cast_id,zsmul_eq_mul,
      windingFormula b p dis r tg wg (List.Subset.refl c)]
    ring

#print axioms Homology.relations
end Klein.Mark
