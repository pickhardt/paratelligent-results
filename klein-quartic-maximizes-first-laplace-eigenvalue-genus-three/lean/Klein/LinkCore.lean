import ColumnCauchy
import ColumnFixed
import KAnalyticIdentification
import KAnalyticConjugate

namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section

def Enc (a : P) (F : ℂ → ℂ) := ∃ M, Represents calibrated a F M

def radialF (m : ℕ) (x : ℂ) :=
  ∑ j ∈ range 51, (coeff m j:ℂ) * x^j
def radialD (m : ℕ) (x : ℂ) :=
  ∑ j ∈ range 50, ((j:ℂ)+1) * (coeff m (j+1):ℂ) * x^j
def radialR (m : ℕ) (x : ℂ) :=
  ∑ j ∈ range 51, ((m:ℂ)+j) * (coeff m j:ℂ) * x^j

def single (s : Slice) (d : Bool) (m : ℕ) (y : ℂ) :=
  ∑ j ∈ range 51, (coeff m j:ℂ) * s.monomial d (m+j) j y

def pick (e : Field) (normal d : Bool) := if d then (if normal then e.u else e.t) else e.f

def oneEntry (s m : ℕ) : Field :=
  let e := edge s
  entry e.d (powers (mulP e.z (barP e.z)) 50) (powers e.z 69) m

def EntryOK : Prop := ∀ (s m : ℕ), m ≤ 68 → ∀ (normal d : Bool),
  Enc (pick (oneEntry s m) normal d) (single (Slice.mirror s normal) d m)

end
end Klein.Column
