module

public import DiskCovering.N27.Lower.PhaseClosure.CompactSources
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourceRecipes
public import DiskCovering.N27.Lower.PhaseClosure.FiniteDispatch
public import DiskCovering.N27.Lower.PhaseClosure.GraphBitset

@[expose] public section

/-! One interpretation of original ordinary keys for all four parents.
A row selects the unique compact Data provider by its original library key.
Only one whole-center map is used for every active source arm and anchor.
A failed lookup is explicitly rejected by Valid, before its data can enter
any final exclusion. No source is shared merely on its graph mask.
-/
namespace DiskCovering.N27.PhaseClosure.CompactOrdinaryMaps
open Residual Residual.SourcePathDomain Residual.SourceGraphTransport
open CompactSourcesCodec

structure Row (B : Nat) where
  key : Nat
  shift : Fin B
  reverse : Bool
  centers : Array (Fin 27)

def parseRow (B : Nat) (pool : Array (Array (Fin 27))) : Parser (Row B) := do
  let key ← nat
  let shift ← fin B
  let reverse ← bool
  let index ← fin pool.size
  pure ⟨key,shift,reverse,pool[index.val]'index.isLt⟩

def parser (B : Nat) : Parser (Array (Row B)) := do
  let pool ← array CompactSourceRecipes.parseCenters
  array (parseRow B pool)

def decode (B : Nat) (text : String) : Option (Array (Row B)) :=
  CompactSourcesCodec.parse (parser B) text

namespace Row
variable {B : Nat} (r : Row B)

def data : Data := (CompactSources.ordinaryData B r.key).getD CompactSourcesFormat.emptyData
def center (v : Nat) : Fin 27 := r.centers[v]?.getD 0
def recipes : List (Recipe 27) := CompactSourceRecipes.recipes r.data r.center
def mask : Nat := CompactSourceRecipes.recipesMask r.recipes

def graph : Target B 27 := GraphBitset.target (fun i => CanonicalOII.label i.val) r.mask

end Row

namespace Row
variable {n : Nat} (r : Row (n+1))

def transport : SourceGraphTransport.Certificate r.data r.graph
    (OwnerFrames.frame r.shift r.reverse) where
  center := r.center
  face := fun i => r.recipes.getD i (.point 0)

def Valid : Prop := CompactSources.ordinaryData (n+1) r.key=some r.data ∧
  r.centers.size=27 ∧ r.transport.check=true

instance : Decidable r.Valid := by unfold Valid; infer_instance
def check : Bool := decide r.Valid

theorem original_key (h : r.check=true) :
    CompactSources.ordinaryData (n+1) r.key=some r.data :=
  (show r.Valid from of_decide_eq_true h).1

theorem all_arms_one_map (v : Nat) : r.transport.center v=r.center v := rfl
end Row

namespace Row
/-- The complete closed-angle theorem of this exact original source is
applied after its actual map check. All closed pieces, including endpoints
and source-specific weights, belong to the source provider's theorem. -/
theorem excluded {n : Nat} (r : Row (n+1)) (hB : n+1=16 ∨ n+1=17)
    (h : r.check=true)
    (sources : ∀ key d, CompactSources.ordinaryData (n+1) key=some d →
      FramedSourceFamily.Excluded n d) : FiniteDispatch.Excluded r.graph := by
  intro R C hcount l actual outer reverse mapping realization
  have hv : r.Valid := of_decide_eq_true h
  exact FiniteDispatch.source hB r.transport hv.2.2 (sources r.key r.data hv.1)
    C hcount actual outer reverse mapping realization
end Row



end DiskCovering.N27.PhaseClosure.CompactOrdinaryMaps
