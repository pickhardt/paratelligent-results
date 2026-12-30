import JMBanks
import JMFilter

/-! # The actual index range on a column

CMat is represented on natural-number indices. The real matrices
have eight rows and eight columns. Numerical lookup conventions on
larger indices should impose no condition on geometric evaluations. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

open Column

def SameBlock (A B : CMat) : Prop := ∀ i < 8, ∀ j < 8, A i j = B i j

variable {A B : CMat}

theorem SameBlock.norm (h : SameBlock A B) : frob A = frob B := by
  unfold frob
  congr 1
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  rw [h i (mem_range.mp hi) j (mem_range.mp hj)]

theorem SameBlock.sub (h : SameBlock A B) (F : CMat) : frob (F-A) = frob (F-B) :=
  SameBlock.norm (fun i hi j hj => by simp only [Pi.sub_apply,h i hi j hj])

def SameBlock.retain {p : Bool} {m e : ℝ} (h : SameBlock A B) (b : ClassPerturbation B p m e) :
    ClassPerturbation A p m e where
  retained := A - projected p b.defects
  defects := b.defects
  isometry := b.isometry
  target := by
    have e : SameBlock (A - projected p b.defects) b.retained := by
      intro i hi j hj
      have f := congrFun (congrFun b.formula i) j
      rw [Pi.sub_apply,Pi.sub_apply,h i hi j hj,f,add_sub_cancel_right]
    exact e.norm.trans_le b.target
  formula := by
    funext i j
    rw [Pi.sub_apply,Pi.sub_apply,sub_add_cancel]

theorem bank_agree (h : SameBlock A bankIntegral) (b : Bool) :
    SameBlock (fixedClassModel.exactMatrix b) (filtered ComplexColumn.transports b A) := by
  intro i hi j hj
  rw [bankSum b i j hi hj]
  change _ = A i j + classFactor b *
    ∑ k ∈ range 42, ComplexColumn.shift (class8[k]?.getD default) A i j
  rw [h i hi j hj]
  congr 2
  apply sum_congr rfl
  intro k hk
  have p : k < class8.length := by rw [show class8.length = 42 by decide +kernel]; exact mem_range.mp hk
  rw [List.getElem?_eq_getElem p,Option.getD]
  have q : class8[k] ∈ class8 := List.getElem_mem _
  have z := (List.mem_filter.mp q).1
  simp only [ComplexColumn.shift,LinearMap.coe_mk,AddHom.coe_mk,Trial.backward,
    h _ (ComplexColumn.valid _ z i hi).1 _ (ComplexColumn.valid _ z j hj).1]

#print axioms bank_agree
end
end Klein.Stability
