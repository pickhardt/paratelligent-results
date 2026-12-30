import RegRadial
import RegAngle

/-! # Exact three-variable polynomial for each signed angular channel -/
namespace Bolza.Cert
set_option maxHeartbeats 1800000

def chan (l : ℤ) (r : Option ℕ) : Radial.Block → Poly
  | [] => []
  | q :: p => add (mul (ang r q.1) (radial l q.1 q.2 24)) (chan l r p)

theorem val_chan (z : ℂ) (l : ℤ) (r : Option ℕ) (p : Radial.Block) :
    val z.re z.im (‖z‖^2) (chan l r p) =
      Radial.channel (Radial.expansion l) r p z := by
  induction p with
  | nil => simp [chan,val,Radial.channel]
  | cons q p ih =>
    rw [chan,val_add,val_mul,val_ang,val_radial,ih]
    simp only [Radial.channel,List.map_cons,List.sum_cons]

#print axioms val_chan
end Bolza.Cert
