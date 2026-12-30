import SeventeenMobius
import SeventeenDisplacement
import SeventeenPlane
import Mathlib.Topology.Order.Monotone

/-! # Translations and the displacement definition of the systole

A translation is exhibited in the standard half-plane normal form.
We use every positive translation length. An arbitrary point moves
at least as far as a point on the axis. Conversely the point i on
the axis realizes the length. The equality of the two infima follows
even without picking a shortest primitive conjugacy class. -/
namespace Bolza.Tube
open Real Metric Set PeriodDisk
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000
variable {X : Type}

/-- Change of center in the universal disk, up to rotation. -/
def ChangeCenter (p : X → ℂ → X) : Prop :=
  ∀ x z, z ∈ ball (0:ℂ) 1 → ∃ r : ℂ, ‖r‖ = 1 ∧
    ∀ y ∈ ball (0:ℂ) 1, p (p x z) (r * ((y-z)/(1-star z*y))) = p x y

/-- The dilation by exp ℓ preserves the given projection in these coordinates. -/
structure Translation (f : ℂ → X) (ℓ : ℝ) where
  pos : 0 < ℓ
  a : ℂ
  η : ℂ
  base : 0 < a.im
  unit : ‖η‖ = 1
  deck : ∀ z : ℂ, 0 < z.im →
    f (cayley a η ((exp ℓ : ℂ)*z)) = f (cayley a η z)

/-- The normal form of a nontrivial deck transformation carrying z to w.
This is the geometric classification input for a closed hyperbolic surface. -/
def HyperbolicDeck (p : X → ℂ → X) : Prop :=
  ∀ x z w, z ∈ ball (0:ℂ) 1 → w ∈ ball (0:ℂ) 1 → z ≠ w → p x z = p x w →
    ∃ (ℓ : ℝ) (T : Translation (p x) ℓ) (u : ℂ), 0 < u.im ∧
      z = cayley T.a T.η u ∧ w = cayley T.a T.η ((exp ℓ : ℂ)*u)

def lengths (p : X → ℂ → X) : Set ℝ := {ℓ | ∃ x, Nonempty (Translation (p x) ℓ)}
def systole (p : X → ℂ → X) := sInf (lengths p)

variable {p : X → ℂ → X} {x : X} {ℓ : ℝ}

def Translation.plane (T : Translation (p x) ℓ) (h : ChangeCenter p) : Plane p ℓ where
  pos := T.pos
  q := p x ∘ diskMap ℓ T.a T.η
  period z := by
    simp only [diskMap, Function.comp_apply, upper_shift]
    exact T.deck (upper ℓ z) (upper_pos ℓ z)
  lift w := by
    obtain ⟨r,hr,eq⟩ := h x _ (disk_in T.base T.unit ℓ w)
    obtain ⟨b,hb,bm⟩ := move_cayley T.base T.unit (upper_pos ℓ w)
    refine ⟨r*b,by rw [norm_mul,hr,hb,one_mul],?_⟩
    intro u
    have m := eq _ (disk_in T.base T.unit ℓ u)
    simp only [diskMap,Function.comp_apply,bm _ (upper_pos ℓ u)] at m
    simp only [diskMap,Function.comp_apply,cayley,mul_assoc] at m ⊢
    exact m

theorem Translation.axis_mem (T : Translation (p x) ℓ) : cosh ℓ ∈ displacements p := by
  have h := displacement_axis T.base T.unit ℓ
  have up : 0 < ((exp ℓ : ℂ)*Complex.I).im := by simpa using exp_pos ℓ
  refine ⟨x,_,_,cayley_ball T.base T.unit (by simp : 0 < Complex.I.im),
    cayley_ball T.base T.unit up, ?_,(T.deck Complex.I (by simp)).symm,h.symm⟩
  intro eq
  have e : cosh 0 < cosh ℓ := cosh_strictMonoOn (le_refl (0:ℝ)) T.pos.le T.pos
  rw [eq] at h
  simp [coshDist] at h
  rw [cosh_zero,← h] at e
  exact lt_irrefl _ e

theorem HyperbolicDeck.below (h : HyperbolicDeck p) (D : ℝ) (hd : D ∈ displacements p) :
    ∃ l ∈ lengths p, cosh l ≤ D := by
  obtain ⟨x,z,w,hz,hw,ne,eq,rfl⟩ := hd
  obtain ⟨l,T,u,hu,rfl,rfl⟩ := h x z w hz hw ne eq
  exact ⟨l,⟨x,⟨T⟩⟩,displacement T.base T.unit hu l⟩

theorem length_pos (m : ℓ ∈ lengths p) : 0 < ℓ := by
  obtain ⟨_,⟨T⟩⟩ := m
  exact T.pos

theorem HyperbolicDeck.infimum (h : HyperbolicDeck p) (ne : (displacements p).Nonempty) :
    (lengths p).Nonempty ∧ sInf (displacements p) = cosh (systole p) := by
  obtain ⟨D,hd⟩ := ne
  obtain ⟨l,hl,_⟩ := h.below D hd
  have nl : (lengths p).Nonempty := ⟨l,hl⟩
  have sub : lengths p ⊆ Ici 0 := fun _ hm => (length_pos hm).le
  have bl : BddBelow (lengths p) := ⟨0,fun _ hm => sub hm⟩
  have bi : BddBelow (cosh '' lengths p) := by
    refine ⟨cosh 0, ?_⟩
    rintro _ ⟨l',m,rfl⟩
    exact cosh_strictMonoOn.monotoneOn (le_refl (0:ℝ)) (sub m) (sub m)
  have bd : BddBelow (displacements p) := by
    refine ⟨sInf (cosh '' lengths p), ?_⟩
    intro d m
    obtain ⟨l',n,k⟩ := h.below d m
    exact le_trans (csInf_le bi ⟨l',n,rfl⟩) k
  refine ⟨nl,?_⟩
  rw [systole, MonotoneOn.map_csInf_of_continuousWithinAt continuous_cosh.continuousWithinAt
    (cosh_strictMonoOn.monotoneOn.mono sub) nl bl]
  apply le_antisymm
  · apply le_csInf (nl.image cosh)
    rintro _ ⟨l',⟨x,⟨T⟩⟩,rfl⟩
    exact csInf_le bd T.axis_mem
  · apply le_csInf ⟨D,hd⟩
    intro d m
    obtain ⟨l',n,k⟩ := h.below d m
    exact le_trans (csInf_le bi ⟨l',n,rfl⟩) k

#print axioms Translation.plane
#print axioms HyperbolicDeck.infimum
end
end Bolza.Tube
