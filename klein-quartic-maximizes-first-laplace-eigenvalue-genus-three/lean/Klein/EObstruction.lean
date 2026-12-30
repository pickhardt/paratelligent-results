import EJoin
import EPhase
import EVariation

/-! # A loop which detects a single oriented cuff

The integer change of phase is computed on three independent lifts.
The projection of a chord can touch a cuff at a seam foot. Only the
values at the endpoints matter, so no transversality argument is needed.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def ShortLoop (Y : Type) [MetricSpace Y] : Prop :=
  ∃ a b c : Strand Y, a.run 1 = b.run 0 ∧ b.run 1 = c.run 0 ∧ c.run 1 = a.run 0 ∧
    a.cost + b.cost + c.cost ≤ 3.91 ∧ ∃ F : Y → Phase, Continuous F ∧
    ∃ u v w, Lifts F a u ∧ Lifts F b v ∧ Lifts F c w ∧
      changeOf u + changeOf v + changeOf w = 1

variable {Y Z : Type} [MetricSpace Y] [MetricSpace Z]

theorem ShortLoop.essential (h : ShortLoop Y) :
    ∃ (x : Y) (l : Path x x), ¬ l.Homotopic (.refl x) ∧
      eVariationOn l univ ≤ ENNReal.ofReal 3.91 := by
  obtain ⟨a,b,c,e,f,g,cost,F,hF,u,v,w,hu,hv,hw,H⟩ := h
  exact ⟨_,loop₃ a b c e f g,winding_not_null a b c e f g F hF u v w hu hv hw
    (by rw [H];exact one_ne_zero),
    (variation_loop₃_le a b c e f g).trans (ENNReal.ofReal_le_ofReal cost)⟩

theorem ShortLoop.excludes (h : ShortLoop Y) {L : ℝ} (s : SystolicBound Y L) : L ≤ 3.91 := by
  obtain ⟨x,l,hl,le⟩ := h.essential
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 3.91)).mp ((s x l hl).trans le)

def Strand.image (e : Y ≃ᵢ Z) (a : Strand Y) : Strand Z where
  run t := e (a.run t)
  cont := e.continuous.comp a.cont
  cost := a.cost
  nonneg := a.nonneg
  short t u := by rw [e.dist_eq]; exact a.short t u

theorem Lifts.image {F : Y → Phase} {a : Strand Y} {u : unitInterval → ℝ}
    (h : Lifts F a u) (e : Y ≃ᵢ Z) : Lifts (F ∘ e.symm) (a.image e) u := by
  refine ⟨h.1,fun t => ?_⟩
  change F (e.symm (e (a.run t))) = _
  rw [e.symm_apply_apply]
  exact h.2 t

theorem ShortLoop.image (h : ShortLoop Y) (e : Y ≃ᵢ Z) : ShortLoop Z := by
  obtain ⟨a,b,c,i,j,k,cost,F,hF,u,v,w,hu,hv,hw,H⟩ := h
  exact ⟨a.image e,b.image e,c.image e,congrArg e i,congrArg e j,congrArg e k,cost,
    F ∘ e.symm,hF.comp e.symm.continuous,u,v,w,hu.image e,hv.image e,hw.image e,H⟩

/-- The oriented boundary of one face, read from the incoming ports. -/
def Circuit (A B C : Port) (i j k : Fin 6) :=
  Follows A B i ∧ Follows B C j ∧ Follows C A k ∧ B.1 ≠ A.1 ∧ C.1 ≠ A.1

instance (A B C : Port) (i j k : Fin 6) : Decidable (Circuit A B C i j k) := by
  unfold Circuit
  infer_instance

theorem obstruction (p : Marking) (hw : ∀ i, width p i = 4*scale)
    (d : Fin 6 → Code) (hr : ∀ i, ∃ n : ℤ, shift p i = (digit (d i):ℝ)*scale + n*(8*scale))
    (A B C : Port) (i j k : Fin 6) (hc : Circuit A B C i j k)
    (z : Triple) (hz : Works z (d i) (d j) (d k)) : ShortLoop (Glued p) := by
  obtain ⟨ab,bc,ca,nb,nc⟩ := hc
  obtain ⟨fa,fb,fc,price⟩ := hz
  obtain ⟨a,ai,ao,ac,ap⟩ := short_rod p hw A z.a
  obtain ⟨b,bi,bo,bd,bp⟩ := short_rod p hw B z.b
  obtain ⟨c,ci,co,cc,cp⟩ := short_rod p hw C z.c
  refine ⟨a,b,c,?_,?_,?_,?_,?_⟩
  · rw [ao,bi]
    exact join_points p A B i _ _ _ (hw i) (hr i) ab fa
  · rw [bo,ci]
    exact join_points p B C j _ _ _ (hw j) (hr j) bc fb
  · rw [co,ai]
    exact join_points p C A k _ _ _ (hw k) (hr k) ca fc
  · have le : (z.a.cents:ℝ) + z.b.cents + z.c.cents ≤ 391 := by exact_mod_cast price
    linarith only [le,ac,bd,cc]
  obtain ⟨F,f,hF,hf,localF,foot⟩ := phase_test p A.1 (A.2+1)
  simp only [hw] at foot
  have lift (w : Fin 4) (s : Strand (Glued p)) (e : Bool)
      (ht : ∀ t, ∃ x, s.run t = place p w e x) : Lifts F s (f w ∘ s.run) := by
    refine ⟨(hf w).comp s.cont,fun t => ?_⟩
    obtain ⟨x,hx⟩ := ht t
    rw [Function.comp_apply,hx,localF]
  refine ⟨F,hF,_,_,_,lift _ _ _ ap,lift _ _ _ bp,lift _ _ _ cp,?_⟩
  simp only [changeOf,Function.comp_apply,ao,ai,bo,bi,co,ci,leave,enter]
  rw [foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _),
      foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _),
      foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _)]
  have ne : A.2 ≠ A.2 + 1 := by
    have all : ∀ q : Fin 3, q ≠ q+1 := by decide
    exact all _
  simp [ne,nb,nc]

#print axioms obstruction
#print axioms ShortLoop.essential
end
end Klein.Hexagonal.KleinMap
