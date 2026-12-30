import PathDefs
import BoxReference
import ReplayStates

/-!
Direct interval evaluation of the weighted covariance at the symmetric
point. Sum over the states before taking absolute values. This preserves
the cancellations between distinct entries of a circuit.
-/
namespace Klein.Play
open Klein.Box Klein.Fix Tetra Finset
set_option maxHeartbeats 2000000

def originB : V := fun i =>
  let b := Region.refPoint i
  let e := B.rat 4 100000000
  ⟨(b-e).l,(b+e).h,b.ok && e.ok⟩

def widthsB : V := fun i => if i.val < 6 then B.rat 3 100 else B.rat 5 100

def coordsB (f : Fin 12 → B) := ((List.finRange 12).map f).foldr (· + ·) 0

def massB (n : ℕ) (t : Tab State) : B := totalB (fun j => (t.get j).z) n

def meanB (n : ℕ) (t : Tab State) (k : Fin 12) :=
  totalB (fun j => (t.get j).z * (t.get j).v k) n / massB n t

def slopesB (n : ℕ) (t : Tab State) : Tab Entries :=
  let a := entries (meanB n t)
  tab n fun j => entries (fun k => (t.get j).v k - a.read k)

def gramB (n : ℕ) (t : Tab State) (v : Tab Entries) : B :=
  coordsB fun k => coordsB fun l =>
    (totalB (fun j => (t.get j).z * (v.get j).read k * (v.get j).read l) n).abs * widthsB k * widthsB l

def shapeB (n : ℕ) (t : Tab State) : Bool :=
  let v := slopesB n t
  (List.range n).all (fun j => Region.leCheck (supportB (v.get j).read widthsB) (B.rat 22 100)) &&
    Region.leCheck (gramB n t v) ((B.rat 81 10000)*massB n t)

def initialStates (i : Fin 15) : Tab State :=
  let t := links (hyp originB) widthsB i.val
  tab (2^count i.val) (stateB originB t i.val)

theorem checkedShapes : (List.finRange 15).all
    (fun i => shapeB (2^count i.val) (initialStates i)) = true := by native_decide

theorem origin_has {L : ℝ} {c : Point} (r : Reference L c) : Tracks originB c := by
  have b : Tracks Region.refPoint binary := by
    rw [Region.refPoint, cache_eq]
    intro i
    dsimp only [binary]
    split
    · convert B.rat_has (4*8862963027921551) 18014398509481984 using 1; norm_num
    · convert B.rat_has 8862963027921551 18014398509481984 using 1
  have he : (B.rat 4 100000000).Has (0.00000004:ℝ) := by
    convert B.rat_has 4 100000000 using 1; norm_num
  intro i ok
  have v := abs_le.mp (r.rounding i)
  exact ⟨(((b i).sub he ok).1.trans (mul_le_mul_of_nonneg_right
    (show binary i - 0.00000004 ≤ c i by linarith) unit_pos.le)),
    (mul_le_mul_of_nonneg_right (show c i ≤ binary i + 0.00000004 by linarith)
      unit_pos.le).trans (((b i).add he ok).2)⟩

theorem widths_has : Tracks widthsB widths := by
  intro i
  unfold widthsB widths
  split
  · convert B.rat_has 3 100 using 1; norm_num
  · convert B.rat_has 5 100 using 1; norm_num

private theorem coords_has {f : V} {x : Point} (e : Tracks f x) :
    (coordsB f).Has (∑ k, x k) := by
  have eq : (∑ k, x k) = ((List.finRange 12).map x).sum := by
    rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [eq]
  exact sum_has _ e

private theorem le_ok {u v : B} {s t : ℝ} (hs : u.Has s) (ht : v.Has t)
    (e : Region.leCheck u v = true) : s ≤ t := by
  simp only [Region.leCheck, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨hu, hv⟩, e⟩ := e
  exact le_of_mul_le_mul_right
    ((hs hu).2.trans ((Int.cast_le.mpr e).trans (ht hv).1)) unit_pos

theorem shape_sound {t : Tab State} {w : Word} {c : Point}
    (s : ∀ j, (t.get j).Rep (w.term j) c widths)
    (e : shapeB w.n t = true) : Shape w c := by
  have hm : (massB w.n t).Has (w.value c) :=
    total_has _ fun j _ => (s j).1
  have hp (k : Fin 12) : (meanB w.n t k).Has (Box.mean w c k) :=
    (total_has w.n (fun j _ => (s j).1.mul ((s j).2.1 k))).div hm
  have hv (j : ℕ) : Tracks ((slopesB w.n t).get j).read (slope w c j) := by
    have ce (f : V) : (entries f).read = f := cache_eq f
    simp only [slopesB,tab_get,ce]
    exact fun k => ((s j).2.1 k).sub (hp k)
  have hg : (gramB w.n t (slopesB w.n t)).Has
      (∑ k : Fin 12, ∑ l : Fin 12,
      |∑ j ∈ range w.n, massAt w c j * slope w c j k * slope w c j l| * widths k * widths l) := by
    apply coords_has
    intro k
    apply coords_has
    intro l
    exact (((total_has w.n (fun j _ => ((s j).1.mul (hv j k)).mul (hv j l))).abs.mul
      (widths_has k)).mul (widths_has l))
  have h₁ : (B.rat 22 100).Has (0.22:ℝ) := by
    convert B.rat_has 22 100 using 1; norm_num
  have h₂ : (B.rat 81 10000).Has (0.0081:ℝ) := by
    convert B.rat_has 81 10000 using 1; norm_num
  unfold shapeB at e
  obtain ⟨f,g⟩ := (Bool.and_eq_true _ _).mp e
  refine ⟨?_,le_ok hg (h₂.mul hm) g⟩
  intro j hj
  exact le_ok (support_has (hv j) widths_has) h₁
    (List.all_eq_true.mp f _ (List.mem_range.mpr (mem_range.mp hj)))

theorem everyShape {L : ℝ} {c : Point} (ref : Reference L c) (i : Fin 15) :
    Shape (word i) c := by
  have pos : Box.Positive c := by
    intro j hj
    rw [ref.coordinates,if_pos hj]
    linarith only [ref.bounds.1]
  have hx := origin_has ref
  refine shape_sound (t:=initialStates i) ?_
    (List.all_eq_true.mp checkedShapes i (List.mem_finRange i))
  intro j
  unfold initialStates
  rw [tab_get]
  exact state_has (hyp_has hx) hx widths_has pos i.val j

#print axioms shape_sound
#print axioms everyShape
end Klein.Play
