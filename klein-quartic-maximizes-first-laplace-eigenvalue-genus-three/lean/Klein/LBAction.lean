import LBCocycle
import LBTree
import LBUnitary

/-! # Lift the monomial representation to the tiling -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


theorem product {g h k : Column.G} (u : g ∈ Column.group) (v : h ∈ Column.group)
    (t : k ∈ Column.group) (r : k = g.times h) (p : ∀ i : Fin 8, agrees g h i) (x : Vec) :
    U k t x = U g u (U h v x) := by
  subst k
  ext j
  obtain ⟨i,rfl⟩ := (perm _ t).surjective j
  have e := p i
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at e
  have a : perm _ t i = perm _ u (perm _ v i) := Fin.ext e.1
  rw [move,a,move,move,← mul_assoc,← pow_add,
    ← Gallery.residue ((g.times h).perm i).2,e.2,Gallery.residue]
  rfl

theorem left (w : Wall) (n : Face) (v : Vec) :
    carrier (reflect true w n) v = U (side w) (wall w) (carrier n v) :=
  product _ _ _ (crossing _ _ _) (fun i => (cocycle w n i).1) v

theorem right (w : Wall) (n : Face) (v : Vec) :
    carrier (reflect false w n) v = carrier n (U (side w) (wall w) v) :=
  product _ _ _ (crossing _ _ _) (fun i => (cocycle w n i).2) v

theorem trivial (v : Vec) : carrier 0 v = v := by
  have a : ∀ i : Fin 8, ((rep (0 : Face).val).perm i).1 = i ∧ ((rep (0 : Face).val).perm i).2 = 0 := by decide +kernel
  ext i
  have h := move _ (member 0) v i
  rw [show perm _ (member 0) i = i from Fin.ext (a i).1, (a i).2,pow_zero,one_mul] at h
  exact h

theorem regular (j : Face) :
    ∃ σ : Equiv.Perm Face, ∀ i v, carrier (σ i) v = carrier j (carrier i v) := by
  refine path (fun n => ∃ σ : Equiv.Perm Face, ∀ i v, carrier (σ i) v =
    carrier n (carrier i v)) ?_ ?_ j
  · exact ⟨Equiv.refl _,fun i v => (trivial _).symm⟩
  · rintro w i ⟨σ,s⟩
    refine ⟨σ.trans (reflect true w),?_⟩
    intro k v
    rw [Equiv.trans_apply,left,s,left]

def translate (g : Column.G) : Equiv.Perm Face :=
  if h : g ∈ Column.group then (regular ⟨_,(decode g h).1⟩).choose else Equiv.refl _

theorem translate_act (g : Column.G) (h : g ∈ Column.group) (n : Face) (v : Vec) :
    carrier (translate g n) v = U g h (carrier n v) := by
  rw [translate,dif_pos h,(regular _).choose_spec]
  have e : ∀ k : Face, rep k = g → carrier k (carrier n v) = U g h (carrier n v) := by
    intro k d;subst g;rfl
  exact e _ (decode g h).2

#print axioms translate_act

end
end Klein.Stability.Tiles.Atlas

