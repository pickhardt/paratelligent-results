import LinkCore
import KAnalyticTaylor
namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1900000
variable {a b : P} {F G : ℂ → ℂ}

theorem Enc.add (u : Enc a F) (v : Enc b G) : Enc (addP a b) (fun y => F y + G y) := by
  obtain ⟨_,x⟩ := u
  obtain ⟨_,y⟩ := v
  exact ⟨_,x.add y⟩
theorem Enc.mul (u : Enc a F) (v : Enc b G) : Enc (mulP a b) (fun y => F y * G y) := by
  obtain ⟨_,x⟩ := u
  obtain ⟨_,y⟩ := v
  exact ⟨_,x.mul y⟩
theorem Enc.sub (u : Enc a F) (v : Enc b G) : Enc (subP a b) (fun y => F y - G y) := by
  obtain ⟨_,x⟩ := u
  obtain ⟨_,y⟩ := v
  exact ⟨_,x.sub y⟩
theorem Enc.scale_by (u : Enc a F) (c : Ball) : Enc (scale c a)
    (fun y => exactValue calibrated c * F y) := by
  obtain ⟨_,x⟩ := u
  exact ⟨_,x.scale_by c⟩
theorem Enc.bar (u : Enc a F) {N : ℝ} (v : EdgeAnalytic G N) (e : ∀ y, G y = conj (F (conj y))) :
    Enc (barP a) G := by
  obtain ⟨_,x⟩ := u
  exact ⟨_,x.bar v e⟩
theorem Enc.congr (u : Enc a F) (e : ∀ y, F y = G y) : Enc a G := funext e ▸ u
theorem Enc.coeff (u : Enc a F) (i : ℕ) (hi : i < depth) :
    row calibrated a i = diskCoeff F i := by
  obtain ⟨_,x⟩ := u
  exact x.2 i hi

theorem read_one_fixed : exactValue calibrated (1:Ball) = 1 := by
  change exactValue calibrated (Ball.lit D 0) = 1
  rw [lit_coordinate]
  apply Complex.ext <;> simp [div_self positiveD.ne']
theorem read_half_fixed : exactValue calibrated half = 1/2 := by
  rw [half,exact_div,read_one_fixed]
  norm_num
theorem read_pow_fixed (a : Ball) (n : ℕ) :
    exactValue calibrated (a.pow n) = exactValue calibrated a ^ n := by
  induction n with
  | zero => rw [Ball.pow,read_one_fixed,pow_zero]
  | succ n ih => rw [Ball.pow,exact_mul,ih,pow_succ]

private theorem iter_const (x : ℂ) (k : ℕ) :
    iteratedDeriv (k+1) (fun _ : ℂ => x) = fun _ => 0 := by
  induction k with
  | zero => simp [iteratedDeriv_succ]
  | succ k ih => rw [iteratedDeriv_succ,ih]; simp

theorem disk_const (x : ℂ) (n : ℕ) :
    diskCoeff (fun _ => x) n = if n = 0 then x else 0 := by
  rw [(EdgeAnalytic.constant (le_refl ‖x‖)).taylor,taylorCoeff]
  cases n with
  | zero => simp
  | succ k => simp [iter_const]

theorem enc_singleton (c : Ball) : Enc #[c] (fun _ => exactValue calibrated c) := by
  refine ⟨_, EdgeAnalytic.constant (le_refl _), fun i hi => ?_⟩
  rw [disk_const]
  cases i with
  | zero => rfl
  | succ i => exact row_end _ _ _ (by simp)
theorem enc_one : Enc #[1] (fun _ => 1) := by
  simpa only [read_one_fixed] using enc_singleton 1
theorem enc_empty : Enc #[] (fun _ => 0) := by
  refine ⟨_, EdgeAnalytic.constant (le_refl _), fun i hi => ?_⟩
  rw [row_end _ _ _ (by simp),disk_const,ite_self]

theorem disk_sum {F : ℕ → ℂ → ℂ} {n : ℕ} {M : ℝ}
    (h : ∀ i < n, EdgeAnalytic (F i) M) (k : ℕ) :
    diskCoeff (fun y => ∑ i ∈ range n, F i y) k = ∑ i ∈ range n, diskCoeff (F i) k := by
  induction n with
  | zero => simp [disk_const]
  | succ n ih =>
    have h' : ∀ i < n, EdgeAnalytic (F i) M := fun i hi => h i (by omega)
    simp only [sum_range_succ]
    rw [disk_add (EdgeAnalytic.finite h') (h n (by omega)),ih h']

#print axioms disk_sum
end
end Klein.Column
