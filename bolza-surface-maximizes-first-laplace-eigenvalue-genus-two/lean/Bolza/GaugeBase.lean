import GeoTransportPairing
import GeoSymplectic

/-! Changes of integral marking. If periods transform by S, coordinates
of the same loops transform by the inverse transpose of S. This keeps
the evaluation of any period vector unchanged. -/
namespace Bolza.Geo
open PeriodHodge PC.MarkedCycles
noncomputable section
set_option maxHeartbeats 1600000

structure Gauge where
  e : Change
  symp : ∀ u v, symplectic u v = symplectic (e u) (e v)

namespace Gauge
variable (g h : Gauge)

def id : Gauge := ⟨LinearEquiv.refl ℤ Lattice,fun _ _ => rfl⟩

def inv : Gauge where
  e := g.e.symm
  symp u v := by simpa using (g.symp (g.e.symm u) (g.e.symm v)).symm

def comp : Gauge where
  e := h.e.trans g.e
  symp u v := (h.symp u v).trans (g.symp (h.e u) (h.e v))

def act (w : Lattice) := transpose g.e.symm w

theorem id_complexify (z : Ambient) : Change.complexify id.e z = z := by
  have h : Change.extend id.e = LinearMap.id := by
    apply Change.ext
    intro u
    rw [Change.on_lattice]
    rfl
  exact DFunLike.congr_fun h z

theorem comp_complexify (z : Ambient) :
    Change.complexify (g.comp h).e z = Change.complexify g.e (Change.complexify h.e z) :=
  DFunLike.congr_fun (Change.comp h.e g.e).symm z

theorem inv_complexify (z : Ambient) :
    Change.complexify g.inv.e (Change.complexify g.e z) = z := Change.inv g.e z

theorem complexify_inv (z : Ambient) :
    Change.complexify g.e (Change.complexify g.inv.e z) = z := Change.inv g.e.symm z

theorem pair (w : Lattice) (z : Ambient) :
    (∑ j : Fin 4, (g.act w j : ℂ) * Change.complexify g.e z j) =
      ∑ j : Fin 4, (w j : ℂ) * z j := by
  rw [act,← dual]
  exact congrArg (fun t : Ambient => ∑ i, (w i : ℂ) * t i) (g.inv_complexify z)

theorem separate {w v : Lattice}
    (h : ∀ z : Ambient, (∑ i : Fin 4, (w i : ℂ) * z i) = ∑ i : Fin 4, (v i : ℂ) * z i) :
    w = v := by
  funext j
  have e : (w j : ℂ) = (v j : ℂ) := by simpa [Pi.single_apply] using h (Pi.single j 1)
  exact_mod_cast e

theorem id_act (w : Lattice) : id.act w = w := by
  apply separate
  intro z
  simpa only [id_complexify] using id.pair w z

theorem comp_act (w : Lattice) : (g.comp h).act w = g.act (h.act w) := by
  apply separate
  intro z
  obtain ⟨y,rfl⟩ := (Change.complexify (g.comp h).e).surjective z
  rw [pair,comp_complexify,pair,pair]

theorem inv_act (w : Lattice) : g.inv.act (g.act w) = w := by
  apply separate
  intro z
  have p := g.inv.pair (g.act w) (Change.complexify g.e z)
  rw [inv_complexify,pair] at p
  exact p

theorem act_inv (w : Lattice) : g.act (g.inv.act w) = w := g.inv.inv_act w

#print axioms pair
#print axioms comp_act
#print axioms inv_act

end Gauge
end
end Bolza.Geo
