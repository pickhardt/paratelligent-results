import DCuff
import Mathlib.Topology.Instances.AddCircle

/-! # Embedded circles at the marked cuffs

The signed intervals descend to topological embeddings of the
additive circles of their actual periods. Distinct cuff images
are disjoint. -/
namespace Klein.Hexagonal
open Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

variable (p : Marking) (i : Fin 6) (e : Bool)

def cuffBank (b : Bool) (s : ℝ) : Glued p :=
  (net p).point (bank (terminal i e) b (width p i) s)

def cuffInterval : ℝ → Glued p :=
  (Ici (0:ℝ)).piecewise (cuffBank p i e true) (fun s => cuffBank p i e false (-s))

def cuffCircle : AddCircle (2 * width p i) → Glued p :=
  haveI : Fact (0 < 2 * width p i) := ⟨mul_pos two_pos (width_pos p i)⟩
  AddCircle.liftIco _ (-width p i) (cuffInterval p i e)

theorem cuffInterval_signed (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    cuffInterval p i e (signed b s) = cuffBank p i e b s := by
  cases b
  · rcases hs.eq_or_lt with k|k
    · subst s
      simp only [cuffInterval,piecewise,signed,Bool.false_eq_true,if_false,neg_zero,
        mem_Ici,le_refl,if_true]
      unfold cuffBank bank
      rw [left_seam]
      exact seams p _ true _ _
    · simp [cuffInterval,piecewise,signed,not_le.mpr (neg_lt_zero.mpr k)]
  · simp [cuffInterval,piecewise,signed,hs]

theorem cuffInterval_rep {s : ℝ} (hs : s ∈ Icc (-width p i) (width p i)) :
    ∃ b t, t ∈ Icc 0 (width p i) ∧ s = signed b t ∧
      cuffInterval p i e s = cuffBank p i e b t := by
  rcases le_total 0 s with h|h
  · exact ⟨true,s,⟨h,hs.2⟩,rfl,cuffInterval_signed p i e true h⟩
  have t : 0 ≤ -s := neg_nonneg.mpr h
  have k : s = signed false (-s) := by simp [signed]
  exact ⟨false,-s,⟨t,by linarith only [hs.1]⟩,k,
    (congrArg (cuffInterval p i e) k).trans (cuffInterval_signed p i e false t)⟩

theorem cuffBank_cont (b : Bool) : ContinuousOn (cuffBank p i e b) (Icc 0 (width p i)) := by
  have h := half_cont p (terminal i e).1 (terminal i e).2 b
  unfold halfCuff at h
  rw [terminal_edge] at h
  exact h

theorem cuffInterval_cont : ContinuousOn (cuffInterval p i e) (Icc (-width p i) (width p i)) := by
  apply ContinuousOn.piecewise
  · rintro s ⟨_,hs⟩
    rw [frontier_Ici,mem_singleton_iff] at hs
    subst s
    rw [neg_zero]
    unfold cuffBank bank
    rw [left_seam]
    exact seams p _ true _ _
  · rw [closure_Ici]
    exact (cuffBank_cont p i e true).mono (fun _ h => ⟨h.2,h.1.2⟩)
  · rw [compl_Ici,closure_Iio]
    apply (cuffBank_cont p i e false).comp continuous_neg.continuousOn
    intro s hs
    exact ⟨neg_nonneg.mpr hs.2,neg_le.mp hs.1.1⟩

theorem cuffInterval_ends :
    cuffInterval p i e (-width p i) = cuffInterval p i e (width p i) := by
  change cuffInterval p i e (signed false (width p i)) =
    cuffInterval p i e (signed true (width p i))
  rw [cuffInterval_signed p i e _ (width_pos p i).le,
    cuffInterval_signed p i e _ (width_pos p i).le]
  unfold cuffBank bank
  rw [right_seam _ (width_pos p i)]
  exact seams p _ false _ _

theorem cuffCircle_cont : Continuous (cuffCircle p i e) := by
  haveI : Fact (0 < 2 * width p i) := ⟨mul_pos two_pos (width_pos p i)⟩
  have u : -width p i + 2 * width p i = width p i := by ring
  apply AddCircle.liftIco_continuous
  · rw [u]; exact cuffInterval_ends p i e
  · rw [u]; exact cuffInterval_cont p i e

theorem cuffCircle_signed (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 (width p i)) :
    cuffCircle p i e (signed b s) = cuffBank p i e b s := by
  haveI : Fact (0 < 2 * width p i) := ⟨mul_pos two_pos (width_pos p i)⟩
  have u : -width p i + 2 * width p i = width p i := by ring
  have h : signed b s ∈ Icc (-width p i) (width p i) := by
    cases b <;> simp only [signed,if_true,Bool.false_eq_true,if_false,mem_Icc] <;>
      constructor <;> linarith only [hs.1,hs.2]
  rw [← cuffInterval_signed p i e b hs.1]
  rcases h.2.eq_or_lt with k|k
  · rw [k,←cuffInterval_ends]
    have l : ((width p i : ℝ) : AddCircle (2 * width p i)) =
        ((-width p i : ℝ) : AddCircle (2 * width p i)) := by
      rw [←sub_eq_zero,←AddCircle.coe_sub,show width p i - -width p i = 2 * width p i by ring,
        AddCircle.coe_period]
    rw [l]
    exact AddCircle.liftIco_coe_apply (by rw [u]; exact ⟨le_rfl,neg_lt_self (width_pos p i)⟩)
  exact AddCircle.liftIco_coe_apply (by rw [u]; exact ⟨h.1,k⟩)

theorem cuffCircle_rep (z : AddCircle (2 * width p i)) :
    ∃ b t, t ∈ Icc 0 (width p i) ∧ z = signed b t ∧ cuffCircle p i e z = cuffBank p i e b t := by
  haveI : Fact (0 < 2 * width p i) := ⟨mul_pos two_pos (width_pos p i)⟩
  let E := AddCircle.equivIco (2 * width p i) (-width p i)
  have hs := (E z).property
  obtain ⟨b,t,ht,eq,_⟩ := cuffInterval_rep p i e (s:=(E z).val)
    ⟨hs.1,by linarith only [hs.2]⟩
  have zz : z = (signed b t : ℝ) := by
    rw [←eq]; exact (E.symm_apply_apply z).symm
  exact ⟨b,t,ht,zz,by rw [zz]; exact cuffCircle_signed p i e _ ht⟩

theorem cuffCircle_embedding : IsClosedEmbedding (cuffCircle p i e) := by
  haveI : Fact (0 < 2 * width p i) := ⟨mul_pos two_pos (width_pos p i)⟩
  apply (cuffCircle_cont p i e).isClosedEmbedding
  intro z w h
  obtain ⟨b,s,hs,sz,ez⟩ := cuffCircle_rep p i e z
  obtain ⟨c,t,ht,tw,ew⟩ := cuffCircle_rep p i e w
  rw [ez,ew] at h
  obtain ⟨n,hn⟩ := (cuff_eq_iff (b:=b) (c:=c) (e:=e) hs ht).mp h
  rw [sz,tw,eq_comm,←sub_eq_zero,←AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact ⟨n,by rw [zsmul_eq_mul]; linarith only [hn]⟩

theorem cuffCircle_disjoint {j : Fin 6} (d : Bool) (h : i ≠ j) :
    Disjoint (range (cuffCircle p i e)) (range (cuffCircle p j d)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,k⟩
  obtain ⟨b,s,hs,_,ez⟩ := cuffCircle_rep p i e z
  obtain ⟨c,t,ht,_,ew⟩ := cuffCircle_rep p j d w
  rw [ew,ez] at k
  exact h ((bank_eq_iff (b:=b) (c:=c) (e:=e) (d:=d) hs ht).mp k.symm).1

/-- Read the same point from either side in the two signed arclength coordinates. -/
theorem cuffCircle_twist (z : AddCircle (2 * width p i)) :
    cuffCircle p i true z = cuffCircle p i false (shift p i - z) := by
  obtain ⟨b,s,hs,sz,ez⟩ := cuffCircle_rep p i true z
  obtain ⟨c,t,ht,tw,ew⟩ := cuffCircle_rep p i false (shift p i - z)
  rw [ez,ew]
  apply (stitch_iff (b:=b) (c:=c) hs ht).mpr
  rw [sz,←AddCircle.coe_sub,eq_comm,←sub_eq_zero,←AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff] at tw
  obtain ⟨n,hn⟩ := tw
  rw [zsmul_eq_mul] at hn
  exact ⟨hs,ht,n,by linarith only [hn]⟩

theorem cuffCircle_same_image :
    range (cuffCircle p i true) = range (cuffCircle p i false) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,(cuffCircle_twist p i t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨shift p i - t, by rw [cuffCircle_twist,sub_sub_cancel]⟩

#print axioms cuffCircle_embedding
#print axioms cuffCircle_disjoint
#print axioms cuffCircle_twist
end
end Klein.Hexagonal
