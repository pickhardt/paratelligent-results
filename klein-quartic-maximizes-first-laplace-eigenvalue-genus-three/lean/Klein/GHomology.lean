import GHLocal

/-! # The signed short graph from indexed curve geometry

Parity supplies labels for all nineteen curves. The graph matrix is
formed using one representative per label even before injectivity has
been proved. All diamond equations are derived on the representatives.
Separation and injectivity then follow from the collar comparison.
-/
namespace Klein.ShortGeometry
open Pf Pf.Homology Short
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 17000

variable {lam : ℝ} {l : ℕ → ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (g : ShortGeometry lam l torus) (h : Bounds l)

include h in
theorem arrangement {i j k : ℕ} (hi : i ∈ family) (hj : j ∈ family) (hk : k ∈ family)
    (ij : cross (g.label i) (g.label j) = true)
    (ki : cross (g.label k) (g.label i) = true) (kj : cross (g.label k) (g.label j) = true) :
    Neighborhood lam (l 0) (l i + l j + l k) (Handle torus i j k)
      (Null g.v [i,j,k])
      (Nonempty (Chord (g.plane i j) k (intersection (g.v k) (g.v i)) (intersection (g.v k) (g.v j)))) :=
  g.triples i hi j hj k hk (g.simple h i hi) (g.simple h j hj) (g.simple h k hk)
    (g.once h hi hj ij) (g.once h hk hi ki) (g.once h hk hj kj)

include h in
theorem circuit {i j k : ℕ} (hi : i ∈ family) (hj : j ∈ family) (hk : k ∈ family)
    (ij : cross (g.label i) (g.label j) = true) (e : g.label k = g.label i ^^^ g.label j) :
    Handle torus i j k ∨ CircuitCase lam (l i + l j + l k) := by
  have ki : cross (g.label k) (g.label i) = true := by
    rw [e,Witt.crossAdd,Witt.crossSelf,Witt.crossSym,ij]; rfl
  have kj : cross (g.label k) (g.label j) = true := by
    rw [e,Witt.crossAdd,Witt.crossSelf,ij]; rfl
  apply (g.arrangement h hi hj hk ij ki kj).circuit (h.lower 0).le
  intro a
  have z := (circuit_iff (g.v i) (g.v j) (g.v k)).mp e a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

variable (gap : 2.617 ≤ lam) (free : Free torus)

include h gap free in
theorem lifted {i j k : ℕ} (hi : i ∈ family) (hj : j ∈ family) (hk : k ∈ family)
    (ij : cross (g.label i) (g.label j) = true)
    (ki : cross (g.label k) (g.label i) = true) (kj : cross (g.label k) (g.label j) = true) :
    Nonempty (Chord (g.plane i j) k (intersection (g.v k) (g.v i)) (intersection (g.v k) (g.v j))) :=
  (g.arrangement h hi hj hk ij ki kj).lift (h.lower 0).le gap
    (by linarith only [h.lower i,h.lower j,h.lower k])
    (by linarith only [h.short hi,h.short hj,h.short hk]) (noHandle free _ _ _)

include h gap free in
theorem diamond_indices {i j c d : ℕ} (hi : i ∈ family) (hj : j ∈ family)
    (hc : c ∈ family) (hd : d ∈ family) (ij : cross (g.label i) (g.label j) = true)
    (ci : cross (g.label c) (g.label i) = true) (cj : cross (g.label c) (g.label j) = true)
    (di : cross (g.label d) (g.label i) = true) (dj : cross (g.label d) (g.label j) = true)
    (cd : cross (g.label c) (g.label d) = false) :
    intersection (g.v c) (g.v i) * intersection (g.v d) (g.v j) =
      intersection (g.v c) (g.v j) * intersection (g.v d) (g.v i) := by
  by_cases ne : c = d
  · subst d; exact mul_comm _ _
  obtain ⟨a⟩ := g.lifted h gap free hi hj hc ij ci cj
  obtain ⟨b⟩ := g.lifted h gap free hi hj hd ij di dj
  exact a.diamond b ne (g.blank h hc hd cd) (g.blank h hd hc (by rwa [Witt.crossSym]))
    ((g.count h _ hc _ hi).trans (g.once h hc hi ci))
    ((g.count h _ hc _ hj).trans (g.once h hc hj cj))
    ((g.count h _ hd _ hi).trans (g.once h hd hi di))
    ((g.count h _ hd _ hj).trans (g.once h hd hj dj))

include h gap free in
theorem local_data (sign : Signed (first19 g.label) g.matrix) :
    ShortData lam l g.label torus g.matrix := by
  refine ⟨fun i _ => bound (g.v i),fun _ hi => g.separating h (List.mem_range.mpr hi),
    fun _ hi _ hj ne _ => g.homologous h (List.mem_range.mpr hi) (List.mem_range.mpr hj) ne,
    fun _ hi _ hj _ hk => g.circuit h (List.mem_range.mpr hi) (List.mem_range.mpr hj)
      (List.mem_range.mpr hk),sign,?_⟩
  intro i hi j hj c hc d hd ij ci cj di dj cd
  let r := rep family g.v
  have m (x : ℕ) (hx : x ∈ first19 g.label) :
      r x ∈ family ∧ g.label (r x) = x := section_label hx
  apply g.diamond_indices h gap free (m i hi).1 (m j hj).1 (m c hc).1 (m d hd).1
  all_goals simp only [(m i hi).2,(m j hj).2,(m c hc).2,(m d hd).2]
  all_goals assumption

theorem reduce (gap : 2.617 ≤ lam) (lo : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) :
    ShortData lam l g.label torus g.matrix ∧
    Pf.NoSeven (first19 g.label) ∧ Pf.AllEight (first19 g.label) g.matrix := by
  obtain ⟨sg,rank,n⟩ := first_nineteen g.curves (lo 0).le sorted hi
  exact ⟨g.local_data ⟨lo,sorted,hi⟩ gap free sg,n,rank⟩

theorem exact_entry (gap : 2.617 ≤ lam) (lo : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) {i j : ℕ} (a : i < 19) (b : j < 19) :
    g.matrix (g.label i) (g.label j) = intersection (g.v i) (g.v j) := by
  have u := ((g.reduce gap lo sorted hi free).1.system gap lo sorted hi free).unique
  exact read_matrix u (List.mem_range.mpr a) (List.mem_range.mpr b)

#print axioms reduce
#print axioms exact_entry
end
end Klein.ShortGeometry
