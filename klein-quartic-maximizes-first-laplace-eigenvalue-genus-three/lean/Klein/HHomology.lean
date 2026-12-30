import HHWinding

/-! # A single annular correction on all nineteen primitives

The marking input is the identification on the cut pieces and the
individual route words. Its statement does not assume agreement of
any two turn counts. The common multitwist is obtained from the
signed Pfaffian comparison and the actual disjoint strands.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace Geometry
open Mark
variable {l : ℕ → ℝ} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (a : Geometry lam l torus)
abbrev RouteData := L → L → L → (ℕ → ℕ) → Matrix → Prop

/-- Construct individual route charts after matching the incidence
of pants. The orientation sign is chosen by the integral pairing.
The datum Q describes the metric development before simultaneous
untwisting. -/
def Charts (Q : RouteData) : Prop :=
  ∀ g c q rank, Named g c q → Match a.surface g c q rank →
    ∃ r : Reference g, ∀ (v : ℕ → ℤ) (z : ℤ), (∀ i, Mark.Sign (v i)) → Mark.Sign z →
      EqualOn g (reorient (raw a.surface rank) v z) r.B →
      ∃ n, Nonempty (Sewing a.surface g c q rank r z n) ∧ Q g c q rank n

variable {Q : RouteData} {g c q xs : L}

private theorem agree (charts : a.Charts Q) (p : xs.Perm (first19 a.label))
    (r : RigidOn xs g c q) (name : Named g c q) (m : Match a.surface g c q (a.place xs g))
    (A : Matrix) (sg : Signed (first19 a.label) A) (rank : AllEight (first19 a.label) A)
    (eq : reindex A (indexMap xs g) = raw a.surface (a.place xs g)) :
    ∃ n, Q g c q (a.place xs g) n ∧ Common g c q n := by
  obtain ⟨ref,chart⟩ := charts g c q _ name m
  have sub : xs ⊆ first19 a.label := fun _ hi => p.mem_iff.mp hi
  have s : Signed xs A := ⟨fun i u => sg.labels i (sub u),
    fun i u j v => sg.skew i (sub u) j (sub v),
    fun i u j v => sg.support i (sub u) j (sub v)⟩
  have pf : AllEight xs A := fun t len h => rank t len (fun i hi => sub (h i hi))
  obtain ⟨v,z,vs,zs,e,align⟩ := r.align A ref.B s (ref.signed name.bound) pf ref.rank
  rw [eq] at e align
  obtain ⟨n,⟨sew⟩,q'⟩ := chart v z vs zs e
  exact ⟨n,q',align _ n Coordinates Primitive.form ref.y (sew.realize m v vs)⟩

theorem mark (gap : 2.617 ≤ lam) (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) (charts : a.Charts Q)
    (rigid : Rigid (first19 a.label)) :
    ∃ g c q rank n,
      ((g = C0.g ∧ c = c0 ∧ q = q0) ∨ (g = C1.g ∧ c = c1 ∧ q = q1) ∨
        (g = C2.g ∧ c = c2 ∧ q = q2)) ∧
      (∀ j ∈ g, rank j < 19) ∧ Q g c q rank n ∧ Common g c q n := by
  obtain ⟨xs,p,r⟩ := rigid
  obtain ⟨g,c,q,name,h⟩ : ∃ g c q, Named g c q ∧ RigidOn xs g c q := by
    rcases r with r|r|r
    · exact ⟨C0.g,c0,q0,Or.inl ⟨rfl,rfl,rfl⟩,r⟩
    · exact ⟨C1.g,c1,q1,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),r⟩
    · exact ⟨C2.g,c2,q2,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),r⟩
  obtain ⟨data,_,rk⟩ := (a.ribbon sys sorted).reduce gap sys sorted hi free
  have nd := (data.system gap sys sorted hi free).unique
  obtain ⟨m⟩ := a.matched sys sorted hi p h nd
  obtain ⟨n,ok,u⟩ := a.agree charts p h name m _ data.signed rk rfl
  exact ⟨g,c,q,a.place xs g,n,name,m.early,ok,u⟩

#print axioms mark
end Geometry
end
end Klein.Primitive
