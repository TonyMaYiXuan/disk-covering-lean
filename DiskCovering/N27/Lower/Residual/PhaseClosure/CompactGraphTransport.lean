module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes
public import DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset

@[expose] public section

/-! Compact original maps. All four parent families share the
same parser and actual interpretation. Original keys select the sole data
provider; full/positive arms determine all cheap recipes and required edges.
Source and auxiliary transport use one literal whole-center function.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactGraphTransport

open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

structure Row (B count : Nat) where
  source : Fin count
  shift : Fin B
  reverse : Bool
  fixedOwners : Bool
  centers : Array (Fin 27)

def parseRow (B count : Nat) (pool : Array (Array (Fin 27))) : Parser (Row B count) := do
  let source ← fin count
  let shift ← fin B
  let reverse ← bool
  let fixedOwners ← bool
  let index ← fin pool.size
  return ⟨source,shift,reverse,fixedOwners,pool[index.val]'index.isLt⟩

def parser (B count : Nat) : Parser (Array (Row B count)) := do
  let pool ← array DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.parseCenters
  array (parseRow B count pool)

def decode (B count : Nat) (text : String) : Option (Array (Row B count)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parse (parser B count) text

namespace Row
variable {B count : Nat} (data auxiliary : Fin count → Data) (r : Row B count)

def center (v : Nat) : Fin 27 := r.centers[v]?.getD 0
def sourceFaces : List (Recipe 27) := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.recipes (data r.source) r.center
def auxiliaryFaces : List (Recipe 27) := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.recipes (auxiliary r.source) r.center
def mask : Nat := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.recipesMask (r.sourceFaces data) |||
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.recipesMask (r.auxiliaryFaces auxiliary)

def graph : Target B 27 where
  owner := fun i => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val
  edge := fun a b => decide (a ≠ b) &&
    (r.mask data auxiliary).testBit (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.index a b)

end Row

namespace Row
variable {n count : Nat} (data auxiliary : Fin count → Data) (r : Row (n+1) count)

def sourceTransport : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate (data r.source)
    (r.graph data auxiliary) (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame r.shift r.reverse) where
  center := r.center
  face := fun f => (r.sourceFaces data).getD f (.point 0)

def auxiliaryTransport : DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate (auxiliary r.source)
    (r.graph data auxiliary) (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame r.shift r.reverse) where
  center := r.center
  face := fun f => (r.auxiliaryFaces auxiliary).getD f (.point 0)

def Valid : Prop :=
  r.centers.size = 27 ∧ (data r.source).check=true ∧ (auxiliary r.source).check=true ∧
  (r.sourceTransport data auxiliary).check=true ∧
  (r.auxiliaryTransport data auxiliary).check=true ∧
  (r.fixedOwners=true → ∀ i : Fin (n+1),
    r.center i.val=(r.graph data auxiliary).owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner r.shift r.reverse i))

instance : Decidable (r.Valid data auxiliary) := by unfold Valid; infer_instance
def check : Bool := decide (r.Valid data auxiliary)

/-- A shared record never introduces a second source/path site function. -/
theorem same_centers :
    (r.sourceTransport data auxiliary).center =
      (r.auxiliaryTransport data auxiliary).center := rfl

end Row

namespace Row
/-- A row is interpreted only after both original packets and both
transport checks have passed.  Every family uses this one rule. -/
theorem excluded {n count : Nat} (data auxiliary : Fin count → Data)
    (r : Row (n+1) count) (hb : n+1=16 ∨ n+1=17)
    (hc : r.check data auxiliary=true)
    (hsource : DiskCovering.N27.Lower.Residual.PhaseClosure.PairedSourceFamily.Excluded n (data r.source) (auxiliary r.source)) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (r.graph data auxiliary) := by
  intro R C hcount l actual outer reverse mapping realization
  have h : r.Valid data auxiliary := of_decide_eq_true hc
  exact DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.paired hb
    (r.sourceTransport data auxiliary) (r.auxiliaryTransport data auxiliary)
    h.2.2.2.1 h.2.2.2.2.1 rfl hsource C hcount actual outer reverse mapping realization
end Row


end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactGraphTransport
