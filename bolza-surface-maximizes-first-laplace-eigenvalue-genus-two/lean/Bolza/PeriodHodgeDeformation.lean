import PeriodHodgeSurface
import PeriodHodgeTorelli

/-!
Closedness and cohomology in the fixed complex structure. Testing a
differential against the derivative of every potential is precisely the
weak closedness condition. The cohomology coordinates of a closed form
are its normalized wedge integrals against the conjugate basis and the
original basis, with the two orders chosen to account for the sign.
-/
namespace Bolza.PeriodHodge.Surface
noncomputable section
set_option maxHeartbeats 1800000

variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : Surface H U V W)

def WeakClosed (a : U × V) : Prop :=
  ∀ w : W, d.cup a.1 (d.bar w) = d.cup (d.del w) a.2

def cohom : (U × V) →ₗ[ℝ] Cohom where
  toFun a := (fun j => d.cup a.1 (d.embed (Pi.single j 1)), fun j => d.cup (d.eta j) a.2)
  map_add' a b := by
    apply Prod.ext <;> funext j <;> simp only [Prod.fst_add,Prod.snd_add,map_add,
      LinearMap.add_apply,Pi.add_apply]
  map_smul' r a := by
    apply Prod.ext <;> funext j <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
      map_smul,LinearMap.smul_apply,Pi.smul_apply]

theorem cohom_harmonic (i : Fin 2) (v : V) :
    d.cohom (d.eta i,v) = (Pi.single i 1, fun j => d.cup (d.eta j) v) := by
  refine Prod.ext ?_ rfl
  funext j
  change d.cup (d.eta i) (d.embed (Pi.single j 1)) = (Pi.single i 1 : Pair) j
  rw [d.dual]
  simp only [Pi.single_apply,eq_comm]

theorem cohom_exact (w : W) : d.cohom (d.del w,d.bar w) = 0 := by
  exact Prod.ext (funext fun i => d.closed w (Pi.single i 1)) (funext fun i => d.hol i w)

theorem closed_harmonic (i : Fin 2) (v : V) (hv : v ∈ d.model.K) :
    d.WeakClosed (d.eta i,v) := by
  obtain ⟨z,rfl⟩ := hv
  intro w
  exact (d.hol i w).trans (d.closed w z).symm

theorem closed_add_exact {b : U × V} (hb : d.WeakClosed b) (w : W) :
    d.WeakClosed (b + (d.del w,d.bar w)) := by
  intro t
  change d.cup (b.1 + d.del w) (d.bar t) = d.cup (d.del t) (b.2 + d.bar w)
  rw [map_add,LinearMap.add_apply,map_add,hb t,d.stokes]

/-- The external regularity input sends a weakly closed differential of
the deformed type to the marked holomorphic plane. The reference plane
contains the two classes of the original normalized holomorphic basis. -/
structure Deformation (S X : Type) where
  atlas : Atlas S X
  deform : H → S
  base : S
  baseBasis : ∀ i : Fin 2, (Pi.single i 1,0) ∈ atlas.periods base
  regular : ∀ h, ‖h‖ ≤ 0.033 → ∀ x, d.WeakClosed (x,d.M h x) →
    d.cohom (x,d.M h x) ∈ atlas.periods (deform h)

namespace Deformation
variable {d} {S X : Type} (a : Deformation d S X)

def realization : Realization d.model S X where
  atlas := a.atlas
  deform := a.deform
  rep b c := d.WeakClosed b ∧ d.cohom b = c
  harmonic := fun i v hv => ⟨d.closed_harmonic i v hv,d.cohom_harmonic i v⟩
  exactForm := by
    intro b c h w
    refine ⟨d.closed_add_exact h.1 w,?_⟩
    change d.cohom (b + (d.del w,d.bar w)) = c
    rw [map_add,d.cohom_exact,add_zero,h.2]
  regular := by
    rintro h hh x _ ⟨hx,rfl⟩
    exact a.regular h hh x hx

theorem origin (s : S) (hs : ∀ i : Fin 2, (Pi.single i 1,0) ∈ a.atlas.periods s) :
    a.atlas.periods s = d.model.periodPlane 0 := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simpa only [periodColumn,map_zero,Pi.zero_def] using hs i
  · rw [a.atlas.rank,d.model.plane_rank]

/-- No normalization assertion about the output of the deformation
map is needed. It follows from its regularity at zero and Torelli. -/
theorem zero (tor : ClassicalTorelli a.atlas.cohom) :
    a.atlas.forget (a.deform 0) = a.atlas.forget a.base := by
  apply a.atlas.equal tor
  rw [a.origin a.base a.baseBasis]
  apply a.origin
  intro i
  have e := a.regular 0 (by norm_num) (d.eta i) (by
    rw [map_zero,LinearMap.zero_apply]
    exact d.closed_harmonic i _ d.model.K.zero_mem)
  simpa only [map_zero,LinearMap.zero_apply,d.cohom_harmonic,Pi.zero_def] using e

#print axioms realization
#print axioms zero
end Deformation
end
end Bolza.PeriodHodge.Surface
