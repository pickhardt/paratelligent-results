import BoxReference
import BoxState
import MetricSeam

/-!
Restrict the trace exponents to the straight segment from the regular
surface to the marked point. The segment lies inside the coordinate
bounds of the short-path seam estimate. A common slope m can be taken
out of the exponential sum without changing the seam derivatives.
-/
namespace Klein.Box.Tetra
open Real Finset Seam
noncomputable section
set_option maxHeartbeats 2400000

def seg (c x : Point) (s : ℝ) : Point := fun i => c i + (x i - c i)*s

@[simp] theorem seg_zero (c x : Point) : seg c x 0 = c := by
  funext i
  simp [seg]

@[simp] theorem seg_one (c x : Point) : seg c x 1 = x := by
  funext i
  simp [seg]

variable {c x : Point} {L : ℝ}

private theorem small (h : Close x c) (i : Fin 12) (hi : i.val < 6) :
    |(x-c) i| ≤ 0.03 := by
  simpa only [Pi.sub_apply,if_pos hi,show (0.030:ℝ) = 0.03 by norm_num] using h i

private theorem floor (ref : Reference L c) (h : Close x c) (i : Fin 12) (hi : i.val < 6) :
    ∀ s ∈ Set.Icc (0:ℝ) 1, 1.93 ≤ c i + (x-c) i * s := by
  intro s hs
  have hc : c i = L/2 := by rw [ref.coordinates,if_pos hi]
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp (small h i hi)).1 hs.1
  linarith only [hc, ref.bounds.1, hl, hs.2]

private def entry (ref : Reference L c) (h : Close x c) (a : Link) : Entry where
  p := a.plusArg c
  q := a.minusArg c
  r := c a.i
  t := c a.j
  u := (x-c) a.i
  v := a.sign * (x-c) a.j
  w := (x-c) a.k
  d := (x-c) a.j
  hu := small h _ a.hi
  hv := by
    have e : |a.sign| = 1 := by
      rcases sq_eq_one_iff.mp a.sq with e|e <;> simp [e]
    rw [abs_mul,e,one_mul]
    exact small h _ a.hj
  hw := small h _ a.hk
  hd := by rw [mul_pow,a.sq,one_mul]
  hr := floor ref h _ a.hi
  ht := floor ref h _ a.hj

private theorem entry_f (ref : Reference L c) (h : Close x c) (a : Link) (s : ℝ) :
    (entry ref h a).jet.f s = a.value (seg c x s) := by
  have p : a.plusArg c + a.plusArg (x-c)*s = a.plusArg (seg c x s) := by
    simp only [Link.plusArg,seg,Pi.sub_apply]
    ring
  have q : a.minusArg c + a.minusArg (x-c)*s = a.minusArg (seg c x s) := by
    simp only [Link.minusArg,seg,Pi.sub_apply]
    ring
  unfold Link.plusArg at p
  unfold Link.minusArg at q
  simp only [entry,Entry.jet,half,plus,cl,sl,Link.value,Link.plusArg,Link.minusArg,p,q]
  rfl

private theorem entry_g (ref : Reference L c) (h : Close x c) (a : Link) :
    (entry ref h a).jet.g 0 = dot (a.grad c) (x-c) := by
  simp only [entry,Entry.jet,half,plus,cl,sl,Link.grad,dot_add,dot_basis,mul_zero,add_zero]
  ring

/-- A state of a triangular or quadrilateral circuit after subtracting
the linear term m*s common to all states. -/
def along (ref : Reference L c) (h : Close x c) (i : Fin 15) (j : ℕ) (m : ℝ) :
    Klein.Seam.Route where
  a := ((word i).term j).c + dot ((word i).term j).v c
  b := dot ((word i).term j).v (x-c) - m
  seams := ((word i).term j).links.map (entry ref h)
  count := by
    simp only [word,route,List.length_map,List.length_range,count]
    split <;> decide

theorem along_f (ref : Reference L c) (h : Close x c) (i : Fin 15) (j : ℕ) (m s : ℝ) :
    (along ref h i j m).jet.f s = ((word i).term j).value (seg c x s) - m*s := by
  have e (l : List Link) : (Seam.fold (l.map (entry ref h))).f s =
      (l.map (fun a => a.value (seg c x s))).sum := by
    induction l with
    | nil => simp [Seam.fold,aff]
    | cons a l ih => simp only [List.map_cons,Seam.fold,plus,entry_f,ih,List.sum_cons]
  have d (v : Point) : dot v (seg c x s) = dot v c + dot v (x-c)*s := by
    simp only [dot,seg,Pi.sub_apply,mul_add,sum_add_distrib,sum_mul,mul_assoc]
  simp only [along,Seam.Route.jet,plus,aff,e,Box.Route.value,d]
  ring

theorem along_g (ref : Reference L c) (h : Close x c) (i : Fin 15) (j : ℕ) (m : ℝ) :
    (along ref h i j m).jet.g 0 = dot (((word i).term j).grad c) (x-c) - m := by
  have e (l : List Link) : (Seam.fold (l.map (entry ref h))).g 0 =
      dot (l.map (fun a => a.grad c)).sum (x-c) := by
    induction l with
    | nil => simp [Seam.fold,aff,dot]
    | cons a l ih => simp only [List.map_cons,Seam.fold,plus,entry_g,ih,List.sum_cons,dot_add]
  simp only [along,Seam.Route.jet,plus,aff,e,Box.Route.grad,dot_add]
  ring

#print axioms along_f
#print axioms along_g
end
end Klein.Box.Tetra
