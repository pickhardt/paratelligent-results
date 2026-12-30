import JGNormal

/-! # Recover the integral reference pairing by reflection

Apply the coordinate reversal to both curves. Its orientation reverses
the intersection, while the individual Euler lifts change by full turns.
Comparison determines twice the intersection without needing a signed
matrix for the nineteen labels. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

namespace Double
variable (d : Double c)
def y (t : ℕ) :=
  if t ∈ c then d.cuff t else d.loop (which (idOf c t)) (offset c t)

private theorem shift (i j : ℕ) (hi : i < 7) (hj : j < 7)
    (r v : Lift) (hr : Legal c i r) (hv : Legal c j v) {s : Mark.L} (nd : s.Nodup) (sub : s ⊆ c) :
    form (expand d i r (-r) s) (expand d j v (-v) s) =
    form (d.loop i r) (d.loop j v) -
      (s.map (fun p => (r p - v p)*flow c i p*flow c j p)).sum := by
  induction s with
  | nil => simp [expand,show ∀ f : Lift, slide f (-f) [] = f from fun f => by funext p; simp [slide]]
  | cons p s ih =>
    obtain ⟨hp,hs⟩ := List.cons_subset.mp sub
    obtain ⟨new,ns⟩ := List.nodup_cons.mp nd
    have a : form (expand d i r (-r) s) (d.cuff p) = flow c i p :=
      d.read i hi _ (hr.slide _ _) p hp
    have b : form (d.cuff p) (expand d j v (-v) s) = -flow c j p := by
      refine (skew _ _).trans (congrArg Neg.neg ?_)
      exact d.read j hj _ (hv.slide _ _) p hp
    rw [advance d hi hr _ hp new,advance d hj hv _ hp new]
    simp only [map_sub,map_zsmul,AddMonoidHom.sub_apply,app_z,Pi.neg_apply,
      d.disjoint _ hp _ hp,a,b,ih ns hs,List.map_cons,List.sum_cons]
    simp only [Int.cast_id,zsmul_eq_mul]
    ring

theorem incidence (n : Primitive.Named g c q) {t p : ℕ} (ht : t ∈ g) (hp : p ∈ c) :
    form (d.y t) (d.y p) = inc c t p := by
  unfold y inc
  rw [if_pos hp]
  by_cases h : t ∈ c
  · rw [if_pos h,if_pos h,d.disjoint _ h _ hp]
  · rw [if_neg h,if_neg h,d.read _ (index_lt n ht h) _ (valid _) _ hp]

theorem twice (n : Primitive.Named g c q) (nd : c.Nodup)
    {t w : ℕ} (ht : t ∈ g) (hw : w ∈ g) (hc : t ∉ c) (wc : w ∉ c) :
    2 * form (d.y t) (d.y w) = pairing c t w := by
  have hi := index_lt n ht hc
  have hj := index_lt n hw wc
  have e := d.anti (d.loop (which (idOf c t)) (offset c t)) (d.loop (which (idOf c w)) (offset c w))
  rw [flip d hi (valid t),flip d hj (valid w),d.shift _ _ hi hj _ _ (valid _) (valid _) nd
    (List.Subset.refl c)] at e
  simp only [y,pairing,inc,if_neg hc,if_neg wc]
  linarith only [e]

def reference (n : Primitive.Named g c q) (nd : c.Nodup) : Primitive.Reference g where
  y := d.y
  count := by
    intro t ht w hw
    obtain ⟨u,v,_⟩ := verify n
    change (form (d.y t) (d.y w)).natAbs = _
    by_cases wc : w ∈ c
    · rw [d.incidence n ht wc]
      exact u _ ht _ wc
    by_cases tc : t ∈ c
    · have k : form (d.y t) (d.y w) = -form (d.y w) (d.y t) := skew _ _
      rw [k,Int.natAbs_neg,d.incidence n hw tc,u _ hw _ tc]
      have e : cross w t = cross t w := by unfold cross;rw [Nat.xor_comm ((w >>> 3) &&& t)]
      rw [e]
    have k := congrArg Int.natAbs (d.twice n nd ht hw tc wc)
    rw [Int.natAbs_mul,v _ ht tc _ hw wc] at k
    norm_num at k
    split <;> split at k <;> first | contradiction | omega

#print axioms reference
end Double
end Weave
end
end Klein.Pants
