import NextProduct
import NextTwin

/-! # Composition of arithmetic disk maps

The paired embeddings and the two determinant identities survive the
same matrix product. A chain of disk maps therefore has a single
admissible representative. -/

namespace Bolza.Quasi.Mirrors.Oct
noncomputable section

theorem Admissible.mul {a b a' b' c d c' d' : ℂ}
    (h : Admissible a b a' b') (k : Admissible c d c' d') :
    Admissible (first (root-1) a b c d) (second a b c d)
      (first (-root-1) a' b' c' d') (second a' b' c' d') := by
  obtain ⟨diag,off⟩ := product_twins h k
  exact ⟨diag,off,h.det.mul k.det,h.alt.mul k.alt⟩

def Related (z w : ℂ) : Prop :=
  ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ ∃ a b a' b', Admissible a b a' b' ∧ eval a b z = w

theorem Related.trans {z w v : ℂ} (h : Related z w) (k : Related w v) :
    Related z v := by
  obtain ⟨hz,hw,c,d,c',d',q,rfl⟩ := h
  obtain ⟨_,hv,a,b,a',b',p,e⟩ := k
  exact ⟨hz,hv,_,_,_,_,p.mul q,(eval_comp p.det q.det hz hw).trans e⟩

#print axioms Admissible.mul
#print axioms Related.trans
end
end Bolza.Quasi.Mirrors.Oct
