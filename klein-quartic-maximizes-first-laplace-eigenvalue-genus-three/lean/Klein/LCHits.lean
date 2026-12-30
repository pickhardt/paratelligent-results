import LCLocal

/-! # The finite list of crossings, counted by parameter pairs

Half-open traversals prevent double counting when an intersection
is at the endpoint of a chosen period. The finiteness proof partitions
both parameters into intervals of half the shortest length. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

theorem bin {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d)
    (h : ⌊x/d⌋₊ = ⌊y/d⌋₊) : |y-x| < d := by
  have a := Nat.floor_le (div_nonneg hx hd.le)
  have b := Nat.floor_le (div_nonneg hy hd.le)
  have c := Nat.lt_floor_add_one (x/d)
  have e := Nat.lt_floor_add_one (y/d)
  rw [h] at a c
  have e' : |y-x| / d = |y/d-x/d| := by rw [← sub_div,abs_div,abs_of_pos hd]
  rw [← div_lt_one hd,e',abs_lt]
  constructor <;> linarith

namespace Family
variable (a : Family l)

theorem finite (i j : ℕ) : (a.hits i j).Finite := by
  obtain ⟨d,hd,lo⟩ := a.shortest
  let f (r : ℝ) := ⌊r/(d/2)⌋₊
  let k (x : V) := (f x.1,f x.2)
  have m : Set.MapsTo k (a.hits i j) (Set.Icc (0,0) (f (l i),f (l j))) := by
    intro p hp
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,
      Nat.floor_mono (div_le_div_of_nonneg_right hp.2.1.2.le (half_pos hd).le),
      Nat.floor_mono (div_le_div_of_nonneg_right hp.2.2.1.2.le (half_pos hd).le)⟩
  have h : Set.InjOn k (a.hits i j) := by
    intro p hp q hq e
    have a₁ := bin hp.2.1.1 hq.2.1.1 (half_pos hd) (congrArg Prod.fst e)
    have a₂ := bin hp.2.2.1.1 hq.2.2.1.1 (half_pos hd) (congrArg Prod.snd e)
    exact a.unique hp hq (fun n => by linarith only [a₁,a₂,lo n])
  by_contra u
  exact Set.infinite_of_injOn_mapsTo h m u (Set.finite_Icc _ _)

def pairs (i j : ℕ) := (a.finite i j).toFinset
theorem mem {i j : ℕ} {p : V} : p ∈ a.pairs i j ↔ p ∈ a.hits i j := Set.Finite.mem_toFinset _

theorem some {i j : ℕ} (h : i ≠ j) :
    (a.pairs i j).Nonempty ↔ ∃ x y, a.path i x = a.path j y := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,_,(a.mem.mp hp).2.2.2⟩
  · rintro ⟨x,y,e⟩
    obtain ⟨r,hr,er⟩ := a.inPeriod i x
    obtain ⟨s,hs,es⟩ := a.inPeriod j y
    exact ⟨(r,s),a.mem.mpr ⟨h,hr,hs,er.trans (e.trans es.symm)⟩⟩

end Family

structure Cycles (l : ℕ → ℝ) extends Family l where
  v : ℕ → Coordinates
  poincare : ∀ i j, (∑ p ∈ toFamily.pairs i j, toFamily.sign i j p) = intersection (v i) (v j)

namespace Cycles
variable (a : Cycles l)

def surface : Surface l where
  Point := a.Point
  path := a.path
  period i := a.primitive i
  v := a.v
  signs i j := (a.toFamily.pairs i j).toList.map (a.toFamily.sign i j)
  unit i j d h := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    unfold Family.sign
    split <;> simp
  self i := by
    have e : a.toFamily.pairs i i = ∅ := by
      ext p
      simp [a.toFamily.mem, Family.hits]
    simp [e]
  count i j := by
    classical
    rw [← a.poincare,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  incidence i j ne := by
    rw [List.length_map,length_toList,gt_iff_lt,card_pos]
    exact a.toFamily.some ne

theorem card (i j : ℕ) : a.surface.meet i j = (a.toFamily.pairs i j).card := by
  simp [Surface.meet,surface]

#print axioms surface
end Cycles

end Lifted
end
end Klein.Primitive
