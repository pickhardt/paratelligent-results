import VAtlas

/-! The residue column of an immersed projective disk is a global
homogeneous lift. The construction also proves immersion of this lift. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

namespace AffineMap
variable (g : AffineMap)

def column (z : ℂ) : Triple :=
  if h : ‖z‖ < 1 then
    let p := (g.local_lift h).choose_spec.choose
    canonical (p z) (velocity p z)
  else 0

theorem formula {U : Set ℂ} {p : ℂ → Triple} (u : g.Lift U p)
    {z : ℂ} (hz : ‖z‖ < 1) (m : z ∈ U) :
    g.column z = canonical (p z) (velocity p z) := by
  have c := (g.local_lift hz).choose_spec.choose_spec
  rw [column,dif_pos hz]
  exact c.2.agree u c.1 m

theorem valid {z : ℂ} (h : ‖z‖ < 1) : Cone (g.column z) := by
  obtain ⟨U,p,m,u⟩ := g.local_lift h
  rw [g.formula u h m]
  exact ⟨(u.jet m).basepoint,(u.jet m).canonical_curve⟩

theorem value {z : ℂ} (h : ‖z‖ < 1) : ofCone (g.column z) (g.valid h) = g.point z := by
  obtain ⟨U,p,m,u⟩ := g.local_lift h
  refine Eq.trans ?_ (u.matches_point z m)
  exact (ofCone_eq _ _).mpr ⟨_,(u.jet m).nonzero,g.formula u h m⟩

theorem smooth (i : Fin 3) {x : ℂ} (h : ‖x‖ < 1) :
    DifferentiableAt ℂ (fun t => g.column t i) x := by
  obtain ⟨U,p,m,u⟩ := g.local_lift h
  have a := lift_holo u.op u.hol (fun z l => (u.cone z l).1) (fun z l => (u.cone z l).2) u.reg i
  apply (a.differentiableAt (u.op.mem_nhds m)).congr_of_eventuallyEq
  filter_upwards [u.op.mem_nhds m,(isOpen_lt continuous_norm continuous_const).mem_nhds h]
    with z l b using congrFun (g.formula u b l) i

theorem jet {x : ℂ} (h : ‖x‖ < 1) :
    ∃ (a : ℂ) (p v : Triple) (b : ℂ), a ≠ 0 ∧ Tangent p v ∧
      g.column x = a • p ∧ velocity g.column x = (a*1) • v + b • p := by
  obtain ⟨U,p,m,u⟩ := g.local_lift h
  have e : ∀ᶠ z in 𝓝 x, SamePoint (g.column z) (p z) := by
    filter_upwards [u.op.mem_nhds m,(isOpen_lt continuous_norm continuous_const).mem_nhds h]
      with z hz k
    exact (ofCone_eq _ _).mp ((g.value k).trans (u.matches_point z hz).symm)
  obtain ⟨a,b,n,f,d⟩ := velocities (fun i => g.smooth i h)
    (fun i => (u.hol i).differentiableAt (u.op.mem_nhds m)) (u.cone x m).1 e
  exact ⟨a,p x,velocity p x,b,n,u.jet m,f,by rw [mul_one]; exact d⟩

theorem immersed {x : ℂ} (h : ‖x‖ < 1) :
    regular (g.column x) (velocity g.column x) := by
  obtain ⟨a,p,v,b,n,t,e,d⟩ := g.jet h
  obtain ⟨w,hw⟩ := t.immersion
  refine ⟨w,?_⟩
  rw [e,d,wedge_scale,mul_one]
  exact mul_ne_zero (pow_ne_zero 2 n) hw

def uniformizer : Uniformizer where
  F := g.column
  hol := fun i _ h => (g.smooth i (by simpa [mem_ball] using h)).differentiableWithinAt
  valid := fun _ h => g.valid h
  immersion := fun _ h => g.immersed h

theorem reads (z : ℂ) (h : ‖z‖ < 1) : g.uniformizer.mapDisk z = g.point z :=
  (g.uniformizer.map_in h).trans (g.value h)

theorem fixed {x : ℂ} (h : ‖x‖ < 1) :
    canonical (g.column x) (velocity g.column x) = g.column x := by
  obtain ⟨U,p,m,u⟩ := g.local_lift h
  have e : ∀ᶠ z in 𝓝 x, SamePoint (g.column z) (p z) := by
    filter_upwards [u.op.mem_nhds m,(isOpen_lt continuous_norm continuous_const).mem_nhds h]
      with z hz k
    exact (ofCone_eq _ _).mp ((g.value k).trans (u.matches_point z hz).symm)
  obtain ⟨a,b,n,f,d⟩ := velocities (fun i => g.smooth i h)
    (fun i => (u.hol i).differentiableAt (u.op.mem_nhds m)) (u.cone x m).1 e
  conv_lhs => rw [f,d]
  rw [g.formula u h m]
  simpa only [mul_one,one_smul] using (u.jet m).scale n 1 b

#print axioms uniformizer
#print axioms reads
#print axioms fixed
end AffineMap
end
end Klein.Stability.Tiles.Triangulation
