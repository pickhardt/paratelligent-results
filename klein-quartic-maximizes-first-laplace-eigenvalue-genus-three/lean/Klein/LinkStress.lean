import LinkStressBase
import LinkArc
import LinkSum

/-! The stress matrix on each of the three geometric edges. The only
input is the identification of a single radial mode. -/
namespace Klein.Column
noncomputable section

theorem edge_integral (e : EntryOK) (s i j : ℕ) (hi : i < 8) (hj : j < 8) :
    exactValue calibrated (mat (integralMatrix (edge s) (edgeFields (edge s))) i j) =
      quadrature (Trial.stress s i j 0 true).value :=
  edge_integral_of_traces s i j hi hj (enc_edge_z s) (edge_speed s)
    (fun k hk n => trace_enc e s k hk n true)

#print axioms edge_integral
end
end Klein.Column
