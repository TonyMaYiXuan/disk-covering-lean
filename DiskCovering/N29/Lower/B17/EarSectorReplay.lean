module

public import DiskCovering.N29.Lower.B17.EarSectorData
public import DiskCovering.N29.Lower.B17.RepriceExit
meta import DiskCovering.N29.Lower.B17.EarSectorData
meta import DiskCovering.N29.Lower.B17.RepriceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22

/-- Replay original source addresses and reject any record outside the word table. -/
def scanSources {α : Type} (source : List (List Int)) (rows : List α)
    (address : α → Nat) (check : List Int → α → Bool) : Bool :=
  rows.all fun row => match source[address row]? with
    | none => false
    | some word => check word row

def scanSourcesArray {α : Type} (source : List (List Int)) (rows : List α)
    (address : α → Nat) (check : List Int → α → Bool) : Bool :=
  let lookup := source.toArray
  rows.all fun row => match lookup[address row]? with
    | none => false
    | some word => check word row

@[csimp] theorem scanSources_eq_array : @scanSources = @scanSourcesArray := by
  funext α source rows address check
  simp only [scanSources,scanSourcesArray,List.getElem?_toArray]

theorem of_scanSources {α : Type} {source : List (List Int)} {rows : List α}
    {address : α → Nat} {check : List Int → α → Bool}
    (ok : scanSources source rows address check = true) {row : α} {word : List Int}
    (mem : row ∈ rows) (hit : source[address row]? = some word) : check word row = true := by
  have valid := List.all_eq_true.mp ok row mem
  change (match source[address row]? with | none => false | some w => check w row) = true at valid
  rw [hit] at valid
  exact valid

end DiskCovering.N29.Lower.B17.B17Unit22

namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Ear
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

attribute [local irreducible] recipes tickets paths records words

theorem valid_recipes : ∀ j : Fin recipes.size, DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked recipes[j] = true := by native_decide

def valid (w : List Int) (rev : Bool) (q : Witness) : Bool :=
  let es := rods faces w
  validFaces w && decide ((segmentSpan q.steps=17 ∧ DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.chargeSum recipes tickets q.steps<1) ∨
    (segmentSpan q.steps=34 ∧ DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.chargeSum recipes tickets q.steps<2)) &&
    DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.chain recipes tickets paths (if rev then reverseEdges 0 es else es) q.start q.steps

def checkAll : Bool :=
  scanSources words records.toList (fun row => row.2.index)
    (fun w row => DiskCovering.N29.Lower.B17.B17Unit22.Reprice.remaining w row.2.index && valid w row.1 row.2)

theorem checked : checkAll = true := by native_decide

theorem checked_record {rev : Bool} {q : Witness} {w : List Int}
    (mem : (rev,q) ∈ records.toList) (hit : words[q.index]? = some w) : valid w rev q = true := by
  exact (Bool.and_eq_true_iff.mp (of_scanSources checked mem hit)).2

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Ear
