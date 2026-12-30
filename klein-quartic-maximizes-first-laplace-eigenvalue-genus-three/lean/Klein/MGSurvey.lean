import MGPanels

/-! # The seven closed developments from local data -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}

open Development Box.Spin
variable {B : Connector d c rank}

def Pinch (x : Point) := ∀ k : Fin 12, k.val < 6 → 1.9 < x k ∧ x k < 2.1

theorem pinch (named : Primitive.Named g c q) (m : Match a g c q rank)
    (lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val)))
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) : Pinch x := by
  intro k hk
  have n : Pants.Named g c q := named
  have e := m.early _ (n.layout.1 k hk)
  constructor <;> linarith only [lengths k hk,sys (rank (name c k.val)),short _ e]

namespace Panels
variable {i : ℕ} (v : Panels B x i)

theorem signed (p : Pinch x) (j : ℕ) (hj : j < count i) :
    Peripheral (u x i j) (u x i (j+1)) (otherEnd x i j) (v.seam j) := by
  have u₁ : 1.9 < u x i j ∧ u x i j < 2.1 := p _ (Nat.mod_lt _ (by decide : 0 < 6))
  have u₂ : 1.9 < u x i (j+1) ∧ u x i (j+1) < 2.1 := p _ (Nat.mod_lt _ (by decide : 0 < 6))
  have u₃ : 1.9 < otherEnd x i j ∧ otherEnd x i j < 2.1 := p _ (Nat.mod_lt _ (by decide : 0 < 6))
  apply (v.boundary j hj).signed (by linarith) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

variable (A : B.Stems) (named : Primitive.Named g c q)
theorem gates (hi : which i < 7) (e : Strip.index (which i) = i) :
    Steps (itinerary i) (fun k r =>
      route (sub B i) (k::r) * gen (A.tours named) i k =
        B.collar (which i) (here c i k) * route (sub B i) (k::r)) := by
  have t := A.slideGate named _ hi
  unfold slots at t
  rw [e] at t
  have h := Steps.map (here c i) t
  intro b k r g
  have b' := h b k r g
  simpa only [gen,Connector.Stems.gate,route,List.map_cons,List.map_map,
    sub,Function.comp_def] using b'

def survey (p : Pinch x) (hi : which i < 7) (e : Strip.index (which i) = i) :
    Assembly (A.tours named) x i where
  D := v.D
  seam := v.seam
  pos := v.pos
  pants := v.signed p
  initial := v.start_eq e
  crossings := insert_all _ _ _ _ _ _ _ _ v.finish v.develop v.period (gates A named hi e)

def seven (P : ∀ j : Fin 7, Panels B x (Strip.index j)) (p : Pinch x) :
    Seven (A.tours named) x := by
  intro j
  have e : ∀ k : Fin 7, which (Strip.index k) = k.val := by decide
  exact (P j).survey A named p (by rw [e];exact j.isLt) (by rw [e])

#print axioms seven
end Panels
end Paving
end
end Klein.Pants.Weave
