import ColumnTransport

/-! The complete simultaneous checks on the exact data. -/
namespace Klein.Column

theorem groupCounts : group.length = 336 ∧ class8.length = 42 ∧
    (List.range 3).all (fun i => (transporters i).length == 12) = true := by
  native_decide

theorem checkedEdges : compute.check = true := by native_decide

#print axioms checkedEdges
end Klein.Column
