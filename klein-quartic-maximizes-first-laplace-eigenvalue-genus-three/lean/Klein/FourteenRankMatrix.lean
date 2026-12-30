import FourteenRankCut

/-! Build the integer matrix on parity labels by selecting one of the
original curves for each occurring label. Once the labels are distinct
this matrix agrees with all of the original intersections. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

noncomputable def matrix (I : List ℕ) (v : ℕ → Coordinates) : Matrix :=
  fun i j => intersection (v (rep I v i)) (v (rep I v j))

theorem rank (I : List ℕ) (v : ℕ → Coordinates) :
    AllEight (I.map (label v)) (matrix I v) :=
  coordinateMatrix _ (v ∘ rep I v)

theorem sign_matrix {I : List ℕ} {v : ℕ → Coordinates} {meet : ℕ → ℕ → ℕ}
    (absolute : ∀ i ∈ I, ∀ j ∈ I, (intersection (v i) (v j)).natAbs = meet i j)
    (small : ∀ i ∈ I, ∀ j ∈ I, meet i j ≤ 1) :
    Signed (I.map (label v)) (matrix I v) := by
  refine signed (v ∘ rep I v) (fun _ hi => (section_label hi).2) (fun _ _ _ _ => rfl) ?_
  intro i hi j hj
  have a := (section_label hi).1
  have b := (section_label hj).1
  have u := absolute _ a _ b
  have e := small _ a _ b
  unfold matrix
  omega

theorem read_matrix {I : List ℕ} {v : ℕ → Coordinates}
    (unique : (I.map (label v)).Nodup) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) :
    matrix I v (label v i) (label v j) = intersection (v i) (v j) := by
  have e (x : ℕ) (hx : x ∈ I) : rep I v (label v x) = x := by
    obtain ⟨a,b⟩ := section_label (List.mem_map_of_mem (f := label v) hx)
    exact List.inj_on_of_nodup_map unique a hx b
  rw [matrix,e i hi,e j hj]

#print axioms rank
#print axioms sign_matrix
#print axioms read_matrix
end Klein.Pf.Homology
