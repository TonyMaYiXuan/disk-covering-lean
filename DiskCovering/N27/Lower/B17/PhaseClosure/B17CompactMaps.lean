module

public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.B17.PhaseClosure.B17PrefixMapFamily
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourceRecipes

@[expose] public section

/-! Original B17 map rows in a compact, shared representation.

Only the original source number, mode, owner frame and one whole-center
map are stored. Face recipes and required edges are cheap derived data.
The old `Row.check` is applied to the derived row, so the representation
does not gain a geometric premise or assume a positive arm is a full arm.
One center map is shared literally by the source and its auxiliary paths.
-/
namespace DiskCovering.N27.PhaseClosure.B17CompactMaps

open Residual Residual.SourceGraphTransport B17PrefixMapFamily
open CompactSourcesCodec

structure RawRow where
  source : Fin 1155
  mode : Residual.B17PrefixTransport.MapMode
  shift : Fin 17
  reverse : Bool
  centers : Nat

def parseMode : Parser Residual.B17PrefixTransport.MapMode := do
  match ← nat with
  | 0 => pure .fixed
  | 1 => pure .pricedFree
  | 2 => pure .free
  | _ => reject

def parseRow : Parser RawRow := do
  return ⟨← fin 1155, ← parseMode, ← fin 17, ← bool, ← nat⟩

abbrev parseCenters := CompactSourceRecipes.parseCenters

/-- Required arms are selected from the original full/positive predicate.
The offset is computed from the original ordered face list. -/
abbrev faceLabels := CompactSourceRecipes.faceLabels
abbrev recipe := CompactSourceRecipes.recipe
abbrev recipes := CompactSourceRecipes.recipes
abbrev edgeMask := CompactSourceRecipes.edgeMask
abbrev recipeMask := CompactSourceRecipes.recipeMask
abbrev recipesMask := CompactSourceRecipes.recipesMask

def RawRow.resolve (sources : Sources) (pool : Array (Array (Fin 27)))
    (r : RawRow) : Option Row := do
  let labels ← pool[r.centers]?
  if labels.size ≠ 27 then none else
    let center : Nat → Fin 27 := fun v => labels[v]?.getD 0
    let sourceFaces := recipes (sources r.source).data center
    let auxiliaryFaces := recipes (sources r.source).auxiliary center
    pure {
      source := r.source, mode := r.mode, shift := r.shift,
      reverse := r.reverse, centerLabels := fun v => center v.val,
      sourceFaces := sourceFaces, auxiliaryFaces := auxiliaryFaces,
      edgeMask := recipesMask sourceFaces ||| recipesMask auxiliaryFaces }

def parseRows (sources : Sources) : Parser (Array Row) := do
  let pool ← array parseCenters
  let rows ← array parseRow
  let out ← rows.toList.mapM fun r =>
    match r.resolve sources pool with
    | some q => pure q
    | none => reject
  pure out.toArray

def decode (sources : Sources) (text : String) : Option (Array Row) :=
  CompactSourcesCodec.parse (parseRows sources) text

/-- The public acceptance condition is the original semantic map check.
Decoding alone is never called an actual physical hit. -/
def checkedRows (sources : Sources) (text : String) : Bool :=
  match decode sources text with
  | none => false
  | some rows => decide (rows.size = 3311) &&
      rows.toList.all (fun r => r.check sources)

theorem checkedRows_sound (sources : Sources) (text : String)
    (h : checkedRows sources text=true) :
    ∃ rows, decode sources text=some rows ∧ rows.size=3311 ∧
      ∀ r ∈ rows.toList, r.check sources=true := by
  unfold checkedRows at h
  cases hd : decode sources text with
  | none => simp [hd] at h
  | some rows =>
      rw [hd] at h
      have hh := Bool.and_eq_true_iff.mp h
      exact ⟨rows,rfl,of_decide_eq_true hh.1,List.all_eq_true.mp hh.2⟩

end DiskCovering.N27.PhaseClosure.B17CompactMaps
