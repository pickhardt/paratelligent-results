import BoxState
/-! The mean gradient centers all slopes at the symmetric metric. -/
namespace Klein.Box
open Real Finset
noncomputable section

def widths : Point := fun i => if i.val < 6 then 0.030 else 0.050

def massAt (w : Word) (c : Point) (j : ℕ) : ℝ := exp ((w.term j).value c)

def mean (w : Word) (c : Point) : Point := fun k =>
  (∑ j ∈ range w.n, massAt w c j * (w.term j).grad c k) / w.value c

def slope (w : Word) (c : Point) (j : ℕ) : Point := (w.term j).grad c - mean w c

structure Shape (w : Word) (c : Point) : Prop where
  upper : ∀ j ∈ range w.n, support (slope w c j) widths ≤ 0.22
  gram : (∑ k : Fin 12, ∑ l : Fin 12,
    |∑ j ∈ range w.n, massAt w c j * slope w c j k * slope w c j l| * widths k * widths l)
    ≤ 0.0081 * w.value c

end
end Klein.Box
