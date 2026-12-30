import LinkClassCore
import LinkTransport
import LinkStress

/-! Exact identification of the two class matrices from the edge
quadratures and the two successive permutation sums. -/
namespace Klein.Column

theorem class_from_entries (e : EntryOK) : Trial.ClassIdentification :=
  class_of_laws transport_sum (edge_integral e) stress_phase

#print axioms class_from_entries
end Klein.Column
