import LinkArc
import LinkPowers
import LinkFactor
namespace Klein.Column
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem entries_ok : EntryOK := by
  intro s m hm normal d
  let u := Slice.mirror s false
  let z := (edge s).z
  let v := (edge s).d
  let zs := powers z 69
  let xp := powers (mulP z (barP z)) 50
  let q := polyEval (deriv (radial m)) xp
  let rp := Array.ofFn fun j : Fin 51 => Ball.nat (m+j.val) * polyCoeff (radial m) j.val
  let r := if m = 0 then mulP (barP (zs[1]?.getD #[])) q
    else mulP (zs[m-1]?.getD #[]) (polyEval rp xp)
  let x := fun y => u.z y * u.w y
  let R := fun y => if m = 0 then u.w y * radialD m (x y)
    else u.z y ^ (m-1) * radialR m (x y)
  have a : Enc z u.z := enc_edge_z s
  have b : Enc v u.d := enc_edge_d s
  have t := Slice.mirror_reflected s false
  have c : Enc (barP z) u.w := a.bar u.hw (fun y => (t.coord y).symm)
  have e : Enc (barP v) u.e := b.bar u.he (fun y => (t.vel y).symm)
  have xc : Enc (mulP z (barP z)) x := a.mul c
  have qc : Enc q (fun y => radialD m (x y)) := xc.radialD_eval m
  have rc : Enc r R := by
    by_cases h : m = 0
    · have one : Enc (zs[1]?.getD #[]) u.z :=
        (a.powers_get 69 1 (by decide)).congr fun y => pow_one _
      have bar : Enc (barP (zs[1]?.getD #[])) u.w :=
        one.bar u.hw (fun y => (t.coord y).symm)
      simp only [r,R,if_pos h]
      exact bar.mul qc
    · simp only [r,R,if_neg h]
      exact (a.powers_get 69 (m-1) (by omega)).mul (xc.radialR_eval m)
  have termA := b.mul rc
  have termB := e.mul ((a.powers_get 69 (m+1) (by omega)).mul qc)
  have fix : single (Slice.mirror s normal) d m = factored s m normal d :=
    funext (single_factor s m normal d)
  rw [fix]
  cases d with
  | false => exact (a.powers_get 69 m (by omega)).mul (xc.radialF_eval m)
  | true =>
    cases normal with
    | false => exact termA.add termB
    | true =>
      exact ((termA.sub termB).scale_by (Ball.param 10)).congr fun y => by
        rw [exact_param]
        rfl
#print axioms entries_ok
end
end Klein.Column
