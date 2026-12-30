import NineteenAtlas

/-! # Measurability of the actual raw register vectors

Tracking constant state size and measurable real slots avoids any
measurable-space convention for variable-length register arrays. -/
namespace Bolza.Cub.Trace
open Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

private def Readable (a : Plane → Array ℝ) : Prop :=
  (∃ n, ∀ x, (a x).size = n) ∧ ∀ i, Measurable (fun x => readR (a x) i)

variable {a : Plane → Array ℝ}

private theorem push_readable (ha : Readable a) {v : Plane → ℝ} (hv : Measurable v) :
    Readable (fun x => (a x).push (v x)) := by
  obtain ⟨⟨n,hn⟩,slot⟩ := ha
  refine ⟨⟨n+1,fun x => by rw [Array.size_push,hn]⟩,?_⟩
  intro i
  by_cases h : i = n
  · simp only [readR,Array.getElem?_push,hn,if_pos h,Option.getD_some]
    exact hv
  · simp only [readR,Array.getElem?_push,hn,if_neg h]
    exact slot i

private theorem act_measurable (ha : Readable a) (op : Op) :
    Measurable (fun x => actR (a x) op) := by
  have k := ha.2
  cases op with
  | const _ => exact measurable_const
  | add i j => exact (k i).add (k j)
  | mul i j => exact (k i).mul (k j)
  | neg i => exact (k i).neg
  | inv i => exact (k i).inv
  | sqrt i => exact Real.continuous_sqrt.measurable.comp (k i)
  | geom i => exact (measurable_const.add (k i)).inv

private theorem run_readable (ha : Readable a) (ops : List Op) :
    Readable (fun x => runR ops (a x)) := by
  induction ops generalizing a with
  | nil => exact ha
  | cons op ops ih => exact ih (push_readable ha (act_measurable ha op))

theorem reg_measurable (i : ℕ) : Measurable (fun x : Plane => reg x.1 x.2 i) := by
  have z : Readable (fun _ => init) :=
    ⟨⟨init.size,fun _ => rfl⟩,fun _ => measurable_const⟩
  have p := push_readable (push_readable z measurable_fst) measurable_snd
  exact (run_readable p trial.code).2 i

private theorem vectorT (f : Plane → ℕ → ℝ) (h : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => ![f x 10033, f x 10244, f x 10836]) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact h 10033
  · exact h 10244
  · exact h 10836

theorem T_measurable : Measurable (fun x : Plane => T x.1 x.2) :=
  vectorT (fun x => reg x.1 x.2) reg_measurable

private theorem vectorU (f : Plane → ℕ → ℝ) (h : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => ![f x 12837, f x 12838, f x 13363, f x 13364]) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact h 12837
  · exact h 12838
  · exact h 13363
  · exact h 13364

theorem U_measurable : Measurable (fun x : Plane => U x.1 x.2) :=
  vectorU (fun x => reg x.1 x.2) reg_measurable

private theorem vectorE (f : Plane → ℕ → ℝ) (h : ∀ i, Measurable (fun x => f x i)) :
    Measurable (fun x => ![f x 11469, f x 12009]) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact h 11469
  · exact h 12009

theorem E_measurable : Measurable (fun x : Plane => E x.1 x.2) :=
  vectorE (fun x => reg x.1 x.2) reg_measurable

#print axioms reg_measurable
#print axioms T_measurable
#print axioms U_measurable
#print axioms E_measurable
end
end Bolza.Cub.Trace
