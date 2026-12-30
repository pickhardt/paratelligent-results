import WRealized

/-! # Scalar lifts and the closed jet

A first eigenfunction is a finite sum of scalar basis modes. Keeping
their full two derivatives lets us compare the boundary jets after
changing charts, including the values chosen on null sets. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open scoped Topology RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
attribute [local instance] faces_full
variable {u : UpperUniformization} {g : ℝ}

def Periodic {E : Type} (v : ℂ → E) : Prop :=
  ∀ y t, ‖y‖ < 1 → ‖t‖ < 1 → Related gamma y t → v y = v t

def DiskValue (c : Coding) (w : Bulk) : Prop :=
  ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v (ball (0:ℂ) 1) ∧ Periodic v ∧
    ∀ x : Faces, c.view valL w x = v (place x.1 x.2.val)

theorem scalar_jet (c : Coding) (w : Bulk) (Q : RealField)
    (h : ∀ i, ContDiff ℝ 2 (Q i))
    (e : ∀ x : Faces, c.view valL w x = Q x.1 x.2.val) :
    HasJet Q (c.graph.jet w) := by
  obtain ⟨t,ht⟩ := smooth_jet Q h
  have et : t = c.graph.index w := by
    apply c.graph.closed_jet
    apply Lp.ext
    filter_upwards [ht.value,value_ae (c.graph.index w)] with x hx hy
    exact hx.trans ((e x).symm.trans hy)
  subst t
  exact ht

private def diskSpace (c : Coding) : Submodule ℝ Bulk where
  carrier := {w | DiskValue c w}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiffOn_const,fun _ _ _ _ _ => rfl,?_⟩
    intro x; simp
  add_mem' := by
    rintro z w ⟨v,dv,iv,mv⟩ ⟨u,du,iu,mu⟩
    refine ⟨fun t => v t + u t,dv.add du,?_,?_⟩
    · exact fun y t hy ht h => congrArg₂ (· + ·) (iv _ _ hy ht h) (iu _ _ hy ht h)
    · intro x; simp only [map_add,Pi.add_apply,mv x,mu x]
  smul_mem' := by
    rintro r z ⟨v,dv,iv,mv⟩
    refine ⟨fun t => r * v t,contDiffOn_const.mul dv,?_,?_⟩
    · exact fun y t hy ht h => congrArg (r * ·) (iv _ _ hy ht h)
    · intro x; simp only [map_smul,Pi.smul_apply,smul_eq_mul,mv x]

private theorem mode_lift (c : Coding) (w : D) (h : Lift w) :
    DiskValue c (c.graph.index.symm w) := by
  obtain ⟨v,dv,inv,m⟩ := h
  obtain ⟨P,hp,e⟩ := capped dv
  have eq := c.choose_view valL w (field_cont P hp) (by
    filter_upwards [m] with x hx
    exact hx.trans (e _ _ ((sector_radius x.2.property).trans_lt (by norm_num))).symm)
  refine ⟨v,dv,inv,?_⟩
  intro x
  exact (congrFun eq x).trans (e _ _ ((sector_radius x.2.property).trans_lt (by norm_num)))

theorem scalar_lift (s : ScalarInputs u g) (z : Bulk)
    (hz : (s.coding.domain s.laws).calculus.global z)
    (e : (s.coding.domain s.laws).lap z = g • (s.coding.domain s.laws).u z) :
    DiskValue s.coding z := by
  let b := s.coding.system s.laws s.spectrum.eigenbasis
  have sub : Submodule.span ℝ (Set.range (fun i : {j // b.scalar.eigen j = g} => b.mode i.val))
      ≤ diskSpace s.coding := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mode_lift s.coding _ (s.spectrum.lift i.val)
  exact sub (b.span z hz e)

#print axioms scalar_jet
#print axioms scalar_lift
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
