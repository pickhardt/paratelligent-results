import TreeCore
namespace Klein.Play

def witness : String := include_str "../data/box_certificate.txt"

set_option maxRecDepth 4096 in
theorem accepted : replayText witness = true := by native_decide

#print axioms accepted
end Klein.Play
