import LBSign

/-! # Equivariance under the two radial generators -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


theorem unit (s : Wall) : ray s * conj (ray s) = 1 := unitRoot (u s)

theorem powers {r : ℂ} (h : r * conj r = 1) (z : ℂ) (n a : ℕ) :
    (r * conj z)^(n+a) * conj (r * conj z)^a =
      r^n * (conj z^(n+a)*z^a) ∧
    conj (r * conj z)^(n+a) * (r * conj z)^a =
      conj r^n * (z^(n+a)*conj z^a) := by
  have q : r^a * conj r^a = 1 := by rw [← mul_pow,h,one_pow]
  simp only [map_mul,starRingEnd_self_apply,mul_pow,pow_add]
  constructor
  · linear_combination (r^n * conj z^n * conj z^a * z^a) * q
  · linear_combination (conj r^n * z^n * z^a * conj z^a) * q

theorem term_eq (s : Wall) (hs : s ≠ 2) (i : Fin 8) (n a : ℕ) (hn : n < 79) (z : ℂ) :
    term (ray s * conj z) (perm _ (wall s) i) n a = term z i n a := by
  have q : ray s ^ freq n * conj (ray s) ^ freq n = 1 :=
    by rw [← mul_pow,unit,one_pow]
  obtain ⟨u,v⟩ := mode_relation s hs i n hn
  have w : Trial.vector true (perm _ (wall s) i) n * conj (ray s) ^ freq n =
      Trial.vector false i n := by
    change Trial.vector true ((side s).perm i).1 n * _ = _
    rw [v,mul_assoc,q,mul_one]
  let j := perm _ (wall s) i
  have k : Trial.vector false j n * ray s ^ freq n = Trial.vector true i n := u
  have p := powers (unit s) z (freq n) a
  unfold term
  rw [p.1,p.2,←k,←w]
  unfold j
  ring

theorem radial (s : Wall) (hs : s ≠ 2) (i : Fin 8) (z : ℂ) :
    F (ray s * conj z) (perm _ (wall s) i) = F z i := by
  rw [evaluate,evaluate]
  exact sum_congr rfl (fun n hn =>
    sum_congr rfl (fun a _ => term_eq s hs i n a (mem_range.mp hn) z))

#print axioms radial

end
end Klein.Stability.Tiles.Atlas

