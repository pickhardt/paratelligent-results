import LGFlip

/-! # Reversing the homology, annuli, and metric together -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Reverse
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ} {x : Point}

theorem legal {i : ℕ} {r : Lift} (h : Legal c i r) : Legal c i (-r) := by
  intro p hp
  have v := h p hp
  split <;> rename_i h
  · rw [if_pos h] at v
    exact v.neg
  · rw [if_neg h] at v
    exact v.neg

def turns (s : Sections a c q rank) : Sections a c q rank where
  chart p t y := s.chart p t (-y)
  periodic p hp t ht r k := by
    simpa only [neg_add,Int.cast_neg] using s.periodic p hp t ht (-r) (-k)
  lifts p v t := -s.lifts p v t
  regular p hp t ht h := by
    obtain ⟨u,⟨k,e⟩,r⟩ := s.regular p hp t ht h
    exact ⟨u.neg,⟨-k,by rw [e,neg_add,Int.cast_neg]⟩,by simpa only [neg_neg] using r⟩

def periods (d : Double c) (b : Periods d a x 1) : Periods d a (coords x) (-1) where
  positive := positive b.positive
  transport := d.mirror.comp b.transport
  orientation u v := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d.anti,b.orientation]
    ring
  root j r := b.root j (-r)
  laps j r := b.laps j (-r)
  axial j r := b.axial j (-r)
  homology j hj r hr := by
    have e := d.reverse j hj _ (legal hr)
    rw [neg_neg,b.homology _ hj _ (legal hr),map_zsmul] at e
    exact e.symm
  period j hj r hr := b.period _ hj _ (legal hr)
  support i hi r s u v eq := b.support i hi _ _ (legal u) (legal v)
    (fun j hj => congrArg Neg.neg (eq j hj))
  walk i hi r hr := by
    obtain ⟨w⟩ := b.walk i hi _ (legal hr)
    exact ⟨walk w⟩

theorem cuff_flip (n : Primitive.Named g c q) (p : ℕ) :
    (Integral.witness n).mirror ((Integral.witness n).cuff p) = -(Integral.witness n).cuff p := by
  funext k
  change Integral.reflV (Integral.edgeV c p) k = -Integral.edgeV c p k
  fin_cases k <;> norm_num [Integral.reflV,Integral.edgeV]

def cut (n : Primitive.Named g c q) (b : Cut (Integral.witness n) a g q rank x 1) :
    Cut (Integral.witness n) a g q rank (coords x) (-1) where
  periods := periods _ b.periods
  sections := turns b.sections
  boundaries k hk := by simpa only [coords,if_pos hk] using b.boundaries k hk
  orient p hp := by
    obtain ⟨e,v,h⟩ := b.orient p hp
    refine ⟨-e,by rcases v with rfl|rfl <;> unfold Mark.Sign <;> norm_num,?_⟩
    change (Integral.witness n).mirror (b.periods.transport _) = _
    rw [h,map_zsmul,cuff_flip,neg_smul,smul_neg]
  circuit := b.circuit
  travel t := -b.travel t
  hit := b.hit
  parity t ht tc := legal (b.parity _ ht tc)
  closed t ht tc := by simp only [periods,neg_neg,b.closed _ ht tc]
  displacement p hp t ht h := by
    simp only [turns,Pi.neg_apply,Int.cast_neg,b.displacement _ hp _ ht h]
    ring

#print axioms cut
end Reverse

end
end Klein.Pants.Weave

