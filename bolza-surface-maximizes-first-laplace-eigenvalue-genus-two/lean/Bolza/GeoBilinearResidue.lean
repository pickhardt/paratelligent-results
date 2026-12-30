import GeoBilinearPeriods

/-! Reindexing the coefficient of the product of a primitive and a
second-kind differential. There are finitely many contributing pairs,
regardless of the strides used for the two sparse expansions. -/
namespace Bolza.PC.Bilinear
noncomputable section
set_option maxHeartbeats 1000000

theorem finite_product {f g : Diff} (a : Expansion f) (b : Expansion g) :
    (Function.support (fun n : ℤ => a.coeff n / ((n:ℂ) + 1) * b.coeff (-2-n))).Finite := by
  obtain ⟨m,hm⟩ := a.bounded
  obtain ⟨k,hk⟩ := b.bounded
  apply (Set.finite_Icc m (-2-k)).subset
  intro n hn
  change a.coeff n / ((n:ℂ) + 1) * b.coeff (-2-n) ≠ 0 at hn
  constructor
  · by_contra! e
    simp [hm n e] at hn
  · by_contra! e
    simp [hk (-2-n) (by omega)] at hn

theorem pairing {i j : ℕ} (a : Laurent i) (b : Laurent j) :
    a.pairing b = productResidue (expand a).coeff (expand b).coeff := by
  let f (p : ℤ × ℤ) : ℂ :=
    if p.1 + 1 + p.2 = -1 then
      extended a p.1 / ((p.1:ℂ) + 1) * extended b p.2 else 0
  let g (p : ℕ × ℕ) := (a.exponent p.1,b.exponent p.2)
  let h (k : ℤ) := (k,-2-k)
  have ig : Function.Injective g := by
    intro p q e
    exact Prod.ext (inj a (congrArg Prod.fst e)) (inj b (congrArg Prod.snd e))
  have ih : Function.Injective h := fun _ _ e => congrArg Prod.fst e
  have sg : Function.support f ⊆ Set.range g := by
    rintro ⟨m,n⟩ hne
    change f (m,n) ≠ 0 at hne
    by_cases x : m ∈ Set.range a.exponent
    · by_cases y : n ∈ Set.range b.exponent
      · obtain ⟨p,rfl⟩ := x
        obtain ⟨q,rfl⟩ := y
        exact ⟨(p,q),rfl⟩
      simp [f,outside b n y] at hne
    simp [f,outside a m x] at hne
  have sh : Function.support f ⊆ Set.range h := by
    rintro ⟨m,n⟩ hne
    change f (m,n) ≠ 0 at hne
    by_cases e : m + 1 + n = -1
    · exact ⟨m,Prod.ext rfl (show -2-m = n by omega)⟩
    simp [f,e] at hne
  calc
    a.pairing b = ∑' p, f (g p) := by simp only [Laurent.pairing,f,g,included]
    _ = ∑' p, f p := ig.tsum_eq sg
    _ = ∑' n, f (h n) := (ih.tsum_eq sh).symm
    _ = productResidue (expand a).coeff (expand b).coeff := by
      apply tsum_congr
      intro n
      simp only [f,h,if_pos (show n + 1 + (-2-n) = -1 by omega)]
      rfl

#print axioms finite_product
#print axioms pairing
end
end Bolza.PC.Bilinear
