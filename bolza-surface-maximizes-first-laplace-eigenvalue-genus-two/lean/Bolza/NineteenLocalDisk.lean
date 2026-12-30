import NineteenLocalWeight
import NineteenJetRaw

/-! # Comparing polynomial germs in a mirror coordinate -/
namespace Bolza.Quasi.Lens
open Filter Topology Radial
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

structure MirrorGerm (t : Family) (n : Neighbor) (P U : ℂ → ℝ) where
  W : ℂ → ℂ
  center : W 0 = n.x.point
  turn : HasFDerivAt W (((1-‖n.x.point‖^2)/2 : ℝ) • n.x.turn.toContinuousLinearMap) 0
  regular : DifferentiableAt ℝ (transition n.x t) n.x.point
  identity : (fun w => U w - P w) =ᶠ[𝓝 (0:ℂ)] transition n.x t ∘ W

variable {t : Family} {P U : ℂ → ℝ} {n : Neighbor}

theorem MirrorGerm.changes (h : MirrorGerm t n P U)
    (p : ContDiffAt ℝ 2 P 0) (u : ContDiffAt ℝ 2 U 0) :
    (chartJet U).v - (chartJet P).v = (side t (some n)).diff ∧
    (chartJet U).g - (chartJet P).g = (side t (some n)).grad := by
  have e : chartJet (transition n.x t ∘ h.W) =
      ⟨(chartJet U).v - (chartJet P).v,(chartJet U).g - (chartJet P).g,
        (chartJet U).l - (chartJet P).l⟩ :=
    (chartJet_congr h.identity.symm).trans ((AtJet.ofSmooth u).minus (AtJet.ofSmooth p)).2
  have deriv : HasFDerivAt (transition n.x t) (fderiv ℝ (transition n.x t) n.x.point) (h.W 0) := by
    rw [h.center]; exact h.regular.hasFDerivAt
  have k := (deriv.comp (0:ℂ) h.turn).fderiv
  constructor
  · rw [← show (chartJet (transition n.x t ∘ h.W)).v =
      (chartJet U).v - (chartJet P).v from congrArg Jet.v e]
    exact congrArg (transition n.x t) h.center
  · rw [← show (chartJet (transition n.x t ∘ h.W)).g =
      (chartJet U).g - (chartJet P).g from congrArg Jet.g e]
    simp only [chartJet,dir,k]
    rfl

#print axioms MirrorGerm.changes
end
end Bolza.Quasi.Lens


/-! # The normalized sum of the actual radial polynomials

Each active neighbor supplies a second disk chart and the common
mirror germ. The cutoff depends on its disk radius. Missing neighbors
contribute identically zero. No derivative of the normalized sum or
shifted Laplacian of a polynomial is supplied. -/
namespace Bolza.Quasi.Lens
open Radial Topology Filter
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

def Adjacent (t : Family) (e : Axes) (P U A : ℂ → ℝ) (o : Option Neighbor) : Prop :=
  match o with
  | none => U = P ∧ A = (fun _ => 0)
  | some n =>
    ∃ (Z : ℂ → ℂ) (d : DiskMap Z (side t (some n)).z),
      U = (fun p => e.raw t (Z p)) ∧ A = (fun p => weight (Z p)) ∧
      Nonempty (MirrorGerm t n P U) ∧ ‖(side t (some n)).z‖^2 ≠ 0.17 ∧
      d.G = n.radial ((1-‖(side t (some n)).z‖^2) • (side t (some n)).z)

variable {t : Family} {e : Axes} {P U A : ℂ → ℝ} {o : Option Neighbor}

theorem Adjacent.jets (a : Adjacent t e P U A o) (h : ContDiffAt ℝ 2 P 0) :
    ContDiffAt ℝ 2 U 0 ∧ AtJet A (cutoffJet (side t o)) ∧
    (chartJet U).v - (chartJet P).v = (side t o).diff ∧
    (chartJet U).g - (chartJet P).g = (side t o).grad ∧
    (weight (side t o).z ≠ 0 → (chartJet U).shift (eigen t.idx) = e.res t (side t o).z) := by
  cases o with
  | none =>
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨h,absentJet t,sub_self _,sub_self _,fun hn => False.elim (hn boundary)⟩
  | some n =>
    obtain ⟨Z,d,rfl,rfl,⟨b⟩,sep,axis⟩ := a
    obtain ⟨smooth,eq⟩ := d.raw e t
    obtain ⟨v,g⟩ := b.changes h smooth
    exact ⟨smooth,d.cutoff n.radial axis sep,v,g,fun _ => eq⟩

def DiskGlued (t : Family) (raw : ℝ) (F : ℂ → ℝ) : Prop :=
  ∃ (l : Local) (Z : ℂ → ℂ) (P U V A B : ℂ → ℝ), Nonempty (DiskMap Z l.p) ∧
    P = (fun z => l.e₀.raw t (Z z)) ∧ raw = P 0 ∧
    Adjacent t l.e₁ P U A l.q ∧ Adjacent t l.e₂ P V B l.r ∧
    ∀ᶠ z in 𝓝 (0:ℂ), F z = (P z + (A z * U z + B z * V z))/(1+(A z+B z))

theorem DiskGlued.glued {raw : ℝ} {F : ℂ → ℝ} (a : DiskGlued t raw F) :
    Glued t raw F := by
  obtain ⟨l,Z,P,U,V,A,B,⟨d⟩,rfl,r,q,s,w⟩ := a
  obtain ⟨p,j⟩ := d.raw l.e₀ t
  obtain ⟨u,ha,va,ga,ra⟩ := q.jets p
  obtain ⟨v,hb,vb,gb,rb⟩ := s.jets p
  refine ⟨⟨l,_,U,V,A,B,p,u,v,ha,hb,⟨?_,j,va,vb,ga,gb,ra,rb⟩⟩,r,w⟩
  exact congrArg (l.e₀.raw t) d.center

#print axioms DiskGlued.glued
end
end Bolza.Quasi.Lens
