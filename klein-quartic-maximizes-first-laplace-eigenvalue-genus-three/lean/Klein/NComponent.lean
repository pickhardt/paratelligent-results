import NCore

/-! # Jets of the vector modes
An element of the scalar domain is determined by its values. If these come from an invariant
function with two continuous derivatives, its whole jet is the jet of that function. The
modes at the first level, and the constants, are of this kind. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken WeakJet
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

/-! ### The jet of a scalar element -/

attribute [local instance] faces_full

local notation "reader_" => (s.coding.reader s.laws)

theorem scalar_jet {f : ℂ → ℝ} (d : Regular 2 f) (z : Bulk) (h : ∀ x : Faces, (reader_).value z x = f (place x.1 x.2.val)) :
    ∀ᵐ x ∂μ, let a := flowOf s (fderiv ℝ f) x
      (reader_).dx z x = a.x ∧ (reader_).dy z x = a.y ∧ (reader_).hess z x false false = a.xx ∧
        (reader_).hess z x false true = a.xy ∧ (reader_).hess z x true true = a.yy := by
  have c : ContDiffOn ℝ 2 f (ball (0:ℂ) 1) := fun w hw => (d w (mem_ball_zero_iff.mp hw)).contDiffWithinAt
  obtain ⟨P,hp,e⟩ := capped c
  obtain ⟨w,jet⟩ := smooth_jet P hp
  have r := s.coding.data s.laws P hp w jet
  have small (x : Faces) : ‖x.2.val‖ < 0.4 := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  have same : z = s.coding.graph.index.symm w := by
    apply s.coding.faithful s.laws
    apply Lp.ext
    filter_upwards [continuousRep_ae ((s.coding.domain s.laws).u z),continuousRep_ae ((s.coding.domain s.laws).u (s.coding.graph.index.symm w))]
      with x h1 h2
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact (h x).trans ((e _ _ (small x)).symm.trans (r.value x).symm)
  subst same
  filter_upwards [r.second] with x hx
  have j := chart_jet s d e x
  exact ⟨(r.first x false).trans j.1,(r.first x true).trans j.2.1,(hx _ _).trans j.2.2.1,(hx _ _).trans j.2.2.2.1,(hx _ _).trans j.2.2.2.2⟩

/-- Elements whose values are given by a regular invariant function. -/
def lifted : Submodule ℝ Bulk where
  carrier := {z | ∃ f, Periodic f ∧ Regular 2 f ∧ ∀ x : Faces, (reader_).value z x = f (place x.1 x.2.val)}
  zero_mem' := ⟨fun _ => 0,fun _ _ _ _ => rfl,fun _ _ => contDiffAt_const,fun x => by simp⟩
  add_mem' := by
    rintro a b ⟨f,pf,df,ef⟩ ⟨k,pk,dk,ek⟩
    exact ⟨fun z => f z+k z,fun m hm z hz => congrArg₂ (·+·) (pf m hm z hz) (pk m hm z hz),fun z hz => (df z hz).add (dk z hz),
      fun x => by rw [map_add,Pi.add_apply,ef,ek]⟩
  smul_mem' := by
    rintro r a ⟨f,pf,df,ef⟩
    exact ⟨fun z => r*f z,fun m hm z hz => congrArg (r*·) (pf m hm z hz),fun z hz => contDiffAt_const.mul (df z hz),
      fun x => by rw [map_smul,Pi.smul_apply,ef]; rfl⟩

theorem mode_lifted (n : ℕ) : (s.coding.system s.laws s.spectrum.eigenbasis).mode n ∈ lifted s := by
  obtain ⟨v,dv,inv,m⟩ := s.spectrum.lift n
  obtain ⟨P,hp,e⟩ := capped dv
  obtain ⟨w,jet⟩ := smooth_jet P hp
  have small (x : Faces) : ‖x.2.val‖ < 0.4 := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  have ew : w = s.spectrum.eigenbasis.mode n := by
    apply s.coding.graph.closed_jet
    apply Lp.ext
    filter_upwards [jet.value,m] with x hx hy
    exact hx.trans ((e _ _ (small x)).trans hy.symm)
  subst ew
  have r := s.coding.data s.laws P hp _ jet
  exact ⟨v,fun k hk z hz => (inv z (k.atZ z) hz (k.maps hz) ⟨k,hk,rfl⟩).symm,on_regular dv,fun x => (r.value x).trans (e _ _ (small x))⟩

theorem eigen_lifted (z : Bulk) (h : (s.coding.domain s.laws).calculus.global z)
    (e : (s.coding.domain s.laws).lap z = g • (s.coding.domain s.laws).u z) : z ∈ lifted s := by
  have sub : Submodule.span ℝ (Set.range (fun i : {j // (s.coding.system s.laws s.spectrum.eigenbasis).scalar.eigen j = g} =>
      (s.coding.system s.laws s.spectrum.eigenbasis).mode i.val)) ≤ lifted s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mode_lifted s i.val
  exact sub ((s.coding.system s.laws s.spectrum.eigenbasis).span z h e)

/-! ### Combinations -/

theorem flow_sum {v : Fin 16 → ℂ → ℝ} (d : ∀ k, Regular 2 (v k)) (r : Fin 16 → ℝ) (x : Faces) :
    let a := flowOf s (fderiv ℝ (fun z => ∑ k, r k*v k z)) x
    let b := fun k => flowOf s (fderiv ℝ (v k)) x
    a.x = ∑ k, r k*(b k).x ∧ a.y = ∑ k, r k*(b k).y ∧ a.xx = ∑ k, r k*(b k).xx ∧ a.xy = ∑ k, r k*(b k).xy ∧ a.yy = ∑ k, r k*(b k).yy := by
  have reg : Regular 2 (fun z => ∑ k, r k*v k z) := fun z hz => ContDiffAt.sum fun k _ => contDiffAt_const.mul (d k z hz)
  let G : ℂ → Fin 16 → ℝ := fun z k => v k ((framesOf s).chart x z)
  have dG : ContDiffAt ℝ 2 G 0 := contDiffAt_pi.mpr fun k =>
    (d k _ (((framesOf s).conformal x).inside 0 zero_in)).comp 0 ((((framesOf s).conformal x).smooth 0 zero_in).of_le two_three)
  let l : (Fin 16 → ℝ) →L[ℝ] ℝ := ∑ k, r k • ContinuousLinearMap.proj k
  have le : (fun z => ∑ k, r k*v k z) ∘ (framesOf s).chart x = l ∘ G := by funext z; simp [l,G]
  have G1 := (dG.differentiableAt (by norm_num)).hasFDerivAt
  have c1 (k : Fin 16) (w : ℂ) : fderiv ℝ (v k ∘ (framesOf s).chart x) 0 w = fderiv ℝ G 0 w k :=
    DFunLike.congr_fun ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 16 => ℝ) k).hasFDerivAt.comp 0 G1).fderiv w
  have c2 (k : Fin 16) (w t : ℂ) : secondAt (v k ∘ (framesOf s).chart x) 0 w t = secondAt G 0 w t k :=
    second_component (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 16 => ℝ) k) dG w t
  have m1 (w : ℂ) : local_ s (fderiv ℝ (fun z => ∑ k, r k*v k z)) x 0 w = ∑ k, r k*local_ s (fderiv ℝ (v k)) x 0 w := by
    rw [(local_grad s reg.weaken x).self_of_nhds,le,(l.hasFDerivAt.comp 0 G1).fderiv]
    simp only [(local_grad s (d _).weaken x).self_of_nhds,c1]
    simp [l]
  have m2 (w t : ℂ) : fderiv ℝ (local_ s (fderiv ℝ (fun z => ∑ k, r k*v k z)) x) 0 w t = ∑ k, r k*fderiv ℝ (local_ s (fderiv ℝ (v k)) x) 0 w t := by
    simp only [(local_grad s reg.weaken x).fderiv_eq,(local_grad s (d _).weaken x).fderiv_eq,le]
    change secondAt (l ∘ G) 0 w t = ∑ k, r k*secondAt (v k ∘ (framesOf s).chart x) 0 w t
    rw [second_component l dG]
    simp only [c2]
    simp [l]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [flowOf,jet0,m1,m2,Finset.sum_div,mul_div_assoc]

theorem assemble_sum (f : Fin 16 → ℝ) : assemble f = ∑ k, f k • assemble (Pi.single k 1 : Fin 16 → ℝ) := by
  have e : f = ∑ k, f k • (Pi.single k 1 : Fin 16 → ℝ) := by funext j; simp [Finset.sum_apply,Pi.single_apply]
  have := congrArg assemble e
  rw [map_sum] at this
  simpa only [map_smul] using this

/-- The jets of the vector modes are jets of regular invariant functions. -/
theorem component (z : ColumnSpace Bulk) (h : (generator s).seed.frame.vectors.smooth z) (i : ComplexTest.I) :
    SmoothJet s (s.analysis.tiling.jet z i) := by
  obtain ⟨y,hy,w,rfl,_,⟨c,m⟩,_,_⟩ := h
  have key (k : Fin 16) : (y+w) k ∈ lifted s := by
    refine (lifted s).add_mem (eigen_lifted s (y k) ((global_iff _ _ y).mp hy.1 k) (congrArg (fun t : ColumnSpace Bulk => t k) hy.2)) ?_
    refine ⟨fun _ => takeCoord k c,fun _ _ _ _ => rfl,fun _ _ => contDiffAt_const,fun x => ?_⟩
    exact (take_join (reader_).value w x k).symm.trans (congrArg (takeCoord k) (m x))
  choose v pv dv ev using key
  have jets := ae_all_iff.mpr fun k => scalar_jet s (dv k) ((y+w) k) (ev k)
  let r : Fin 16 → ℝ := fun k => (assemble (Pi.single k 1 : Fin 16 → ℝ) i).re
  let q : Fin 16 → ℝ := fun k => (assemble (Pi.single k 1 : Fin 16 → ℝ) i).im
  have ent (f : Fin 16 → ℝ) : assemble f i = ((∑ k, r k*f k : ℝ):ℂ)+Complex.I*((∑ k, q k*f k : ℝ):ℂ) := by
    rw [assemble_sum]
    have : (∑ k, f k • assemble (Pi.single k 1 : Fin 16 → ℝ)) i = ∑ k, (f k:ℂ)*(assemble (Pi.single k 1 : Fin 16 → ℝ) i) := by
      let p : Vec →ₗ[ℝ] ℂ := (PiLp.proj 2 (fun _ : ComplexTest.I => ℂ) (𝕜:=ℝ) i).toLinearMap
      have t := map_sum p (fun k => f k • assemble (Pi.single k 1 : Fin 16 → ℝ)) Finset.univ
      refine t.trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (p.map_smul _ _).trans (Complex.real_smul)
    rw [this]
    push_cast
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [←Complex.re_add_im (assemble (Pi.single k 1 : Fin 16 → ℝ) i)]
    simp only [r,q]; ring
  have per (t : Fin 16 → ℝ) : Periodic (fun z => ∑ k, t k*v k z) := fun n hn z hz =>
    Finset.sum_congr rfl fun k _ => congrArg (t k*·) (pv k n hn z hz)
  have reg (t : Fin 16 → ℝ) : Regular 2 (fun z => ∑ k, t k*v k z) := fun z hz => ContDiffAt.sum fun k _ => contDiffAt_const.mul (dv k z hz)
  refine ⟨fun z => ∑ k, r k*v k z,fun z => ∑ k, q k*v k z,per r,reg r,per q,reg q,?_⟩
  filter_upwards [jets] with x hx
  have a := flow_sum s dv r x
  have b := flow_sum s dv q x
  have e0 : s.analysis.tiling.jet (y+w) i x = ⟨assemble (fun k => (reader_).value ((y+w) k) x) i,assemble (fun k => (reader_).dx ((y+w) k) x) i,
      assemble (fun k => (reader_).dy ((y+w) k) x) i,assemble (fun k => (reader_).hess ((y+w) k) x false false) i,
      assemble (fun k => (reader_).hess ((y+w) k) x false true) i,assemble (fun k => (reader_).hess ((y+w) k) x true true) i⟩ := rfl
  rw [e0]
  simp only [ent,mix,realJet,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2,value,ev,
    fun k => (hx k).1,fun k => (hx k).2.1,fun k => (hx k).2.2.1,fun k => (hx k).2.2.2.1,fun k => (hx k).2.2.2.2]

#print axioms component
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
