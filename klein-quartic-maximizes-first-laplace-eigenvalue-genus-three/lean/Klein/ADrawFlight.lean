import ADrawGate

/-! A traversal is described on incident tiles. The seam endpoints
are indexed by the suffix of the path. The return and the closed gauge
are consequences of using the initial tile again at the last gate. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}


def arrival (T : Tracks C.surface c q rank) (j t : ℕ) (e : ℤ) :=
  clock T j t 0 (slots c j) + e*l (rank t)

structure Traverse (B : Connector D c rank) (T : Tracks C.surface c q rank)
    (z : Coding D) (j t : ℕ) where
  dir : ℤ
  sign : Mark.Sign dir
  first : Mark.L → Space
  next : ℕ → Space
  base : first (slots c j) = first []
  sleeve : Steps (slots c j) (fun p r =>
    z.Link (rank t) (entrance T j t p) (exitTime T j t p)
      (first (p::r)) (next p) (B.collar j p ^ T.turns t p * B.arc j p))
  bridge : Steps (slots c j) (fun p r =>
    z.Link (rank t) (exitTime T j t p) (clock T j t (arrival T j t dir) r)
      (next p) (first r) (B.seam j p))

namespace Traverse
variable (a : Traverse B T z j t) (h : slots c j ≠ [])

include h in
theorem backTime :
    arrival T j t a.dir = clock T j t (arrival T j t a.dir) (slots c j) + a.dir*l (rank t) := by
  have ec (x y : ℝ) : clock T j t x (slots c j) = clock T j t y (slots c j) := by
    cases e : slots c j with
    | nil => exact (h e).elim
    | cons => rfl
  exact congrArg (· + a.dir*l (rank t)) (ec _ _)

include h in
theorem returns :
    C.path (rank t) (clock T j t (arrival T j t a.dir) (slots c j)) =
    C.path (rank t) (arrival T j t a.dir) := by
  conv_rhs => rw [a.backTime h]
  simp only [←zsmul_eq_mul]
  exact ((C.primitive (rank t)).zsmul a.dir _).symm

def flight : Flight B T z j t where
  finish := arrival T j t a.dir
  same := a.returns h
  elapsed := by
    have e : arrival T j t a.dir - clock T j t (arrival T j t a.dir) (slots c j) =
        a.dir*l (rank t) := sub_eq_of_eq_add' (a.backTime h)
    have p := C.positiveLength (rank t)
    rw [e,abs_mul,abs_of_pos p]
    rcases a.sign with he|he <;> simp [he,p]
  left r := z.gate (C.path (rank t) (clock T j t (arrival T j t a.dir) r)) (a.first r)
  mid p := z.gate (C.path (rank t) (exitTime T j t p)) (a.next p)
  closed := by rw [a.base,a.returns h];rfl
  annulus b p r e := z.passage (a.sleeve b p r e)
  pant b p r e := z.passage (a.bridge b p r e)

include h in
theorem homology :
    D.ab (route (B.segmentAt j (T.turns t)) (slots c j)) = a.dir • C.v (rank t) := by
  let v := a.flight h
  let w := slots c j
  let u := clock T j t v.finish w
  let k := z.sheet (rank t) u * v.left []
  have f := Flight.fold _ _ _ _ _ z v.step
  have e : z.sheet (rank t) v.finish = D.axis (rank t)^a.dir * z.sheet (rank t) u :=
    (congrArg (z.sheet (rank t)) (a.backTime h)).trans (z.signed _ _ _ a.sign)
  change (z.sheet (rank t) u)⁻¹ * z.sheet (rank t) v.finish * v.left [] =
    v.left (slots c j) * route (B.segmentAt j (T.turns t)) (slots c j) at f
  rw [v.closed,e] at f
  have r : D.axis (rank t)^a.dir * k = k * route (B.segmentAt j (T.turns t)) (slots c j) := by
    have z' := congrArg ((z.sheet (rank t) u)*·) f
    dsimp only at z'
    simp only [← mul_assoc,mul_inv_cancel,one_mul] at z'
    simpa only [k,mul_assoc] using z'
  have u' := congrArg D.ab r
  rw [Deck.ab_mul,D.ab_mul k (route _ _),D.ab_power,show D.ab (D.axis (rank t)) = C.v (rank t) from D.axial _,
    add_comm _ (D.ab k)] at u'
  exact (add_left_cancel u').symm

#print axioms flight
#print axioms homology
end Traverse
end
end Klein.Pants.Weave.Paving
