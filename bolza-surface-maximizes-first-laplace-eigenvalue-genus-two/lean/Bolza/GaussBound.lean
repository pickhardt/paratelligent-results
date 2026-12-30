import GaussRule
import IntegralCombine

/-!
# Verifying the hypotheses of analytic quadrature for straight-line programs

We propagate absolute upper bounds, in units of 10⁻⁶⁰, for the holomorphic
extension in each coordinate. A failed test gives no information, and never
certifies a bound. Each reciprocal in the variable part of the program is
proved regular by the reverse triangle inequality.
-/
namespace Bolza.Cub
open Gauss Metric Set MeasureTheory
set_option maxHeartbeats 3000000

abbrev Major := Option ℤ

def absolute : Box → Major
  | .all => none
  | .span l h => some (max (-l) h)
def addM : Major → Major → Major
  | some a, some b => some (a+b)
  | _, _ => none
def mulM : Major → Major → Major
  | some a, some b => some (-(-(a*b)/den))
  | _, _ => none
def geomM : Major → Major
  | some a => if a < den then some (-(-(den*den)/(den-a))) else none
  | _ => none
def readM (a : Array Major) (i : ℕ) : Major := a[i]?.getD none
def actM (a : Array Major) : Op → Major
  | .const n => absolute (.point n)
  | .add i j => addM (readM a i) (readM a j)
  | .mul i j => mulM (readM a i) (readM a j)
  | .neg i => readM a i
  | .geom i => geomM (readM a i)
  | _ => none
def runM (ops : List Op) (a : Array Major) :=
  ops.foldl (fun b op => b.push (actM b op)) a

def diskCap : Major := some (14*10^59)
def unitCap : Major := some den
def enough : Major → Bool
  | none => false
  | some a => decide (a ≤ den*10^24)

def Program.major (p : Program) (k : ℕ) (u v : Major) :=
  readM (runM p.code ((((runB p.setup #[]).map absolute).push u).push v)) (p.out[k]?.getD 0)

def Program.bound (p : Program) (k : ℕ) : Bool :=
  enough (p.major k diskCap unitCap) && enough (p.major k unitCap diskCap)

noncomputable def disk := closedBall (1/2:ℂ) (9/10)

def HoldsM (f : ℝ → ℝ) : Major → Prop
  | none => True
  | some a => ∃ F : ℂ → ℂ, DifferentiableOn ℂ F disk ∧
    (∀ z ∈ disk, (den:ℝ)*‖F z‖ ≤ (a:ℝ)) ∧
    ∀ x ∈ Icc (0:ℝ) 1, F x = (f x:ℂ)

variable {f g : ℝ → ℝ} {u v : Major}

theorem HoldsM.const {r : ℝ} {b : Box} (h : Box.Holds r b) :
    HoldsM (fun _ => r) (absolute b) := by
  cases b with
  | all => trivial
  | span l t =>
    refine ⟨fun _ => (r:ℂ),differentiableOn_const _,fun _ _ => ?_,fun _ _ => rfl⟩
    rw [Complex.norm_real,Real.norm_eq_abs,←abs_of_pos Box.dp,←abs_mul]
    push_cast
    exact abs_le.mpr ⟨by linarith [h.1,le_max_left (-(l:ℝ)) (t:ℝ)],
      h.2.trans (le_max_right _ _)⟩

theorem HoldsM.add (hf : HoldsM f u) (hg : HoldsM g v) :
    HoldsM (fun x => f x + g x) (addM u v) := by
  cases u with
  | none => trivial
  | some a =>
    cases v with
    | none => trivial
    | some b =>
      obtain ⟨F,fd,fb,fe⟩ := hf
      obtain ⟨G,gd,gb,ge⟩ := hg
      refine ⟨fun z => F z + G z,fd.add gd,fun z hz => ?_,fun x hx => ?_⟩
      · push_cast
        linarith only [mul_le_mul_of_nonneg_left (norm_add_le (F z) (G z)) Box.dp.le,
          fb z hz,gb z hz]
      · simp only [fe x hx,ge x hx,Complex.ofReal_add]

theorem HoldsM.neg (hf : HoldsM f u) : HoldsM (fun x => -f x) u := by
  cases u with
  | none => trivial
  | some a =>
    obtain ⟨F,fd,fb,fe⟩ := hf
    refine ⟨fun z => -F z,fd.neg,fun z hz => ?_,fun x hx => ?_⟩
    · rw [norm_neg]; exact fb z hz
    · simp only [fe x hx,Complex.ofReal_neg]

theorem HoldsM.mul (hf : HoldsM f u) (hg : HoldsM g v) :
    HoldsM (fun x => f x * g x) (mulM u v) := by
  cases u with
  | none => trivial
  | some a =>
    cases v with
    | none => trivial
    | some b =>
      obtain ⟨F,fd,fb,fe⟩ := hf
      obtain ⟨G,gd,gb,ge⟩ := hg
      refine ⟨fun z => F z * G z,fd.mul gd,fun z hz => ?_,fun x hx => ?_⟩
      · rw [norm_mul]
        apply le_of_mul_le_mul_left _ Box.dp
        have h := mul_le_mul (fb z hz) (gb z hz) (mul_nonneg Box.dp.le (norm_nonneg _))
          ((mul_nonneg Box.dp.le (norm_nonneg _)).trans (fb z hz))
        have h' := Box.ceilU (a*b) Box.dp'
        push_cast at h' ⊢
        linarith only [h,h']
      · simp only [fe x hx,ge x hx,Complex.ofReal_mul]

theorem HoldsM.geom (hf : HoldsM f u) :
    HoldsM (fun x => (1+f x)⁻¹) (geomM u) := by
  cases u with
  | none => trivial
  | some a =>
    simp only [geomM]
    split
    · rename_i lt
      obtain ⟨F,fd,fb,fe⟩ := hf
      have p : 0 < (den:ℝ) - a := sub_pos.mpr (by exact_mod_cast lt)
      have low (z) (hz : z ∈ disk) : (den:ℝ)-a ≤ den * ‖1+F z‖ := by
        have t := norm_sub_le (1+F z) (F z)
        rw [add_sub_cancel_right,norm_one] at t
        linarith only [mul_le_mul_of_nonneg_left t Box.dp.le, fb z hz]
      have nz (z) (hz : z ∈ disk) : 0 < ‖1+F z‖ :=
        pos_of_mul_pos_right (p.trans_le (low z hz)) Box.dp.le
      have d : DifferentiableOn ℂ (fun z => 1 + F z) disk :=
        (differentiableOn_const _).add fd
      refine ⟨fun z => (1+F z)⁻¹,d.inv (fun z hz => norm_pos_iff.mp (nz z hz)),
        fun z hz => ?_,fun x hx => ?_⟩
      · rw [norm_inv,←div_eq_mul_inv,div_le_iff₀ (nz z hz)]
        have h := Box.ceilU (den*den) (sub_pos.mpr lt)
        rw [Int.cast_mul,Int.cast_sub] at h
        have c := (pos_of_mul_pos_left ((mul_pos Box.dp Box.dp).trans_le h) p.le).le
        apply le_of_mul_le_mul_left _ Box.dp
        linarith only [h,mul_le_mul_of_nonneg_left (low z hz) c]
      · simp only [fe x hx,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
    · trivial

theorem HoldsM.diskCap_ok : HoldsM (fun x => x) diskCap := by
  refine ⟨fun z => z,differentiableOn_id,fun z hz => ?_,fun _ _ => rfl⟩
  have t : ‖z - 1/2‖ ≤ 9/10 := by simpa [disk,Metric.mem_closedBall,dist_eq_norm] using hz
  have q := norm_sub_le (z - 1/2) (-(1/2))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_div,norm_one] at q
  norm_num [den] at q ⊢
  linarith

theorem HoldsM.unitCap_ok {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) :
    HoldsM (fun _ => r) unitCap := by
  refine ⟨fun _ => (r:ℂ),differentiableOn_const _,fun _ _ => ?_,fun _ _ => rfl⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  simpa using mul_le_mul_of_nonneg_left h.2 Box.dp.le

theorem HoldsM.enough (h : HoldsM f u) (e : enough u = true) :
    AnalyticSlice f := by
  cases u with
  | none => contradiction
  | some c =>
    obtain ⟨F,fd,fb,fe⟩ := h
    refine ⟨F,fd,fun z hz => ?_,fun x hx => ?_⟩
    · apply le_of_mul_le_mul_left _ Box.dp
      apply (fb z hz).trans
      simp only [Cub.enough,decide_eq_true_eq] at e
      exact_mod_cast e
    · rw [fe x hx,Complex.ofReal_re]

structure Guard (a : ℝ → Array ℝ) (b : Array Major) : Prop where
  equal : ∀ x, (a x).size = b.size
  get : ∀ i, HoldsM (fun x => readR (a x) i) (readM b i)

variable {a : ℝ → Array ℝ} {b : Array Major}

theorem Guard.push (h : Guard a b) (e : HoldsM f u) :
    Guard (fun x => (a x).push (f x)) (b.push u) := by
  refine ⟨fun x => by simp [h.equal],fun i => ?_⟩
  by_cases hi : i = b.size
  · have eq : (fun x => readR ((a x).push (f x)) i) = f := by
      funext x
      simp only [readR,Array.getElem?_push,h.equal,hi,if_true,Option.getD]
    rw [eq]
    simpa [readM,Array.getElem?_push,hi] using e
  · have eq : (fun x => readR ((a x).push (f x)) i) = fun x => readR (a x) i := by
      funext x
      simp [readR,Array.getElem?_push,h.equal,hi]
    rw [eq]
    simpa [readM,Array.getElem?_push,hi] using h.get i

theorem Guard.act (h : Guard a b) (op : Op) :
    HoldsM (fun x => actR (a x) op) (actM b op) := by
  cases op with
  | const n => exact HoldsM.const (Box.atPoint n)
  | add i j => exact (h.get i).add (h.get j)
  | mul i j => exact (h.get i).mul (h.get j)
  | neg i => exact (h.get i).neg
  | geom i => exact (h.get i).geom
  | inv _ | sqrt _ => trivial

theorem Guard.run (h : Guard a b) (ops : List Op) :
    Guard (fun x => runR ops (a x)) (runM ops b) := by
  induction ops generalizing a b with
  | nil => exact h
  | cons op ops ih => exact ih (h.push (h.act op))

theorem Covered.guard {a : Array ℝ} {b : Array Box} (h : Covered a b) :
    Guard (fun _ => a) (b.map absolute) := by
  refine ⟨fun _ => by simp [h.equal],fun i => ?_⟩
  have eq : readM (b.map absolute) i = absolute (readB b i) := by
    simp only [readM,readB,Array.getElem?_map]
    cases b[i]? <;> rfl
  rw [eq]
  exact HoldsM.const (h.get i)

theorem Program.guard (p : Program) (k : ℕ) (s : HoldsM f u) (t : HoldsM g v) :
    HoldsM (fun x => p.density k (f x) (g x)) (p.major k u v) :=
  (((((empty.run p.setup).guard.push s).push t).run p.code).get (p.out[k]?.getD 0))

theorem Program.analytic (p : Program) (k : ℕ) (ok : p.bound k = true) :
    AnalyticSquare (p.density k) := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun _ hy => (p.guard k HoldsM.diskCap_ok (HoldsM.unitCap_ok hy)).enough x,
    fun _ hx => (p.guard k (HoldsM.unitCap_ok hx) HoldsM.diskCap_ok).enough y⟩

theorem Program.error (p : Program) (k : ℕ) (ok : p.bound k = true) :
    |(∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1, p.density k x y) - p.total k| ≤ 1/10^11 :=
  Gauss.error (p.analytic k ok)

#print axioms Program.error
end Bolza.Cub
