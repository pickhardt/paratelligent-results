import Enumerate
import Classification
namespace Klein.Search
open Pf
def archive := leaves0 ++ leaves1 ++ leaves2 ++ leaves7 ++ leaves8 ++ leaves9
def included (b : Bool) (u : L) :=
  (run b u).all (fun w => archive.any (fun a => a.isPerm w))
end Klein.Search
