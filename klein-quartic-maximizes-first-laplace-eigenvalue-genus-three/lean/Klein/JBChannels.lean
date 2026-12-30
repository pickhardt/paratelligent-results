import JBSeries
/-! The seven Fourier vectors of the actual triangle calculation
and its eighth vector at infinity. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

def ζ : ℂ := parameters 6
def ind (i : ℕ) := (i+2)%7
def rowV (i : ℕ) : Vec := (WithLp.equiv 2 _).symm (fun k : Fin 8 =>
    if k.val=7 then 0 else (ζ ^ ind i)^k.val)
def infV : Vec := (WithLp.equiv 2 _).symm (fun k : Fin 8 => if k.val=7 then 1 else 0)

theorem order7 : ζ ^ 7 = 1 := by
  rw [ζ,parameters,geoPhase,← Complex.exp_nat_mul]
  rw [show ((7:ℕ):ℂ) * (((-(2*t₀):ℝ):ℂ) * Complex.I) = -(2*Real.pi*Complex.I) by
    unfold t₀; push_cast; ring,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]

theorem unitRoot (i : ℕ) : ζ ^ i * conj (ζ ^ i) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,ζ,parameters,norm_geoPhase]
  simp

theorem distinct (i j : ℕ) (h : i%7 ≠ j%7) : ζ ^ ind i ≠ ζ ^ ind j := by
  intro e
  rw [ζ,parameters,geoPhase,← Complex.exp_nat_mul,← Complex.exp_nat_mul] at e
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
      (((ind i:ℂ) * (((-(2*t₀):ℝ):ℂ) * Complex.I)) -
        (ind j:ℂ) * (((-(2*t₀):ℝ):ℂ) * Complex.I)) = 1 by
      rw [Complex.exp_sub,e,div_self (Complex.exp_ne_zero _)])
  have r := congrArg Complex.im hn
  simp [t₀] at r
  have q : (ind i:ℝ) - ind j = -7*(n:ℝ) := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linarith only [r]
  have v : (ind i:ℤ) - ind j = -7*n := by exact_mod_cast q
  unfold ind at v
  omega

theorem geom (i j : ℕ) :
    (∑ k ∈ range 7, (ζ ^ ind j * conj (ζ ^ ind i))^k) =
      if i%7=j%7 then 7 else 0 := by
  split
  · rename_i he
    rw [show ind j = ind i by unfold ind; omega,unitRoot]
    simp
  · rename_i hn
    have v : ζ ^ ind j * conj (ζ ^ ind i) ≠ 1 := by
      intro p
      apply distinct i j hn
      have q := congrArg (fun z => ζ ^ ind i * z) p
      simp only [mul_one] at q
      rw [mul_left_comm,unitRoot,mul_one] at q
      exact q.symm
    apply mul_right_cancel₀ (sub_ne_zero.mpr v)
    rw [geom_sum_mul,mul_pow,← map_pow,← pow_mul,← pow_mul,
      mul_comm (ind j),mul_comm (ind i),pow_mul,pow_mul,order7]
    simp

theorem row_pair (i j : ℕ) :
    ⟪rowV i,rowV j⟫_ℂ = if i%7=j%7 then 7 else 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc,← geom]
  have u : ⟪rowV i (Fin.last 7),rowV j (Fin.last 7)⟫_ℂ = 0 := by
    change ⟪(0:ℂ),(0:ℂ)⟫_ℂ = 0
    simp
  rw [u,add_zero,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  change ⟪(if k.val=7 then 0 else (ζ ^ ind i)^k.val),
    (if k.val=7 then 0 else (ζ ^ ind j)^k.val)⟫_ℂ = _
  rw [if_neg (by omega),if_neg (by omega),RCLike.inner_apply,mul_pow,map_pow]

theorem row_orth (i : ℕ) : ⟪rowV i,infV⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  intro k _
  change ⟪(if k.val=7 then 0 else (ζ ^ ind i)^k.val),
    (if k.val=7 then (1:ℂ) else 0)⟫_ℂ = _
  split <;> simp

theorem inf_norm : ⟪infV,infV⟫_ℂ = 1 := by
  rw [PiLp.inner_apply,sum_eq_single (Fin.last 7)]
  · change ⟪(1:ℂ),(1:ℂ)⟫_ℂ = _
    simp
  · intro i _ h
    have p : i.val ≠ 7 := fun v => h (Fin.ext v)
    have q : infV i = 0 := if_neg p
    simp [q]
  · simp

def fourier : Channels where
  v := rowV
  u := infV
  pair := row_pair
  left := row_orth
  right := by intro i; rw [← inner_conj_symm (𝕜:=ℂ),row_orth,map_zero]
  unit := inf_norm
#print axioms fourier
end
end Klein.Stability.Tiles
