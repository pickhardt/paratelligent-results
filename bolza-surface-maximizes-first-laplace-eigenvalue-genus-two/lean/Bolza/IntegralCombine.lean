import IntegralCode
namespace Bolza.Cub
open Gauss
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def combine (t : List (List (List Box))) (k : ℕ) :=
  weighted (fun i => weighted (entry t k i) 80) 80

noncomputable def Program.total (p : Program) (k : ℕ) :=
    ∑ i : Fin 80, val weightN i * ∑ j : Fin 80, val weightN j *
      p.density k (val nodeN i) (val nodeN j)

theorem combine_ok (p : Program) (k : ℕ) : Box.Holds (p.total k) (combine p.table k) :=
  weighted_ok (f:=fun i => weighted (entry p.table k i) 80) (g:=fun i => ∑ j : Fin 80, val weightN j * p.density k (val nodeN i) (val nodeN j))
    (fun i => weighted_ok (f:=entry p.table k i) (g:=fun j => p.density k (val nodeN i) (val nodeN j))
      (fun j => table_ok p k i j))

end Bolza.Cub
