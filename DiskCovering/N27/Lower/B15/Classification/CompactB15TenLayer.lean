module

public import DiskCovering.N27.Lower.B15.Classification.B15TenFinite
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages

@[expose] public section

/-! Complete compact B15 ten-shell finite table. Original source and state keys
are retained. Required physical pairs, padding and the word/ear slot table are
reconstructed from the unique source data and the same global center map.
The unchanged map/front/core predicates remain the acceptance conditions. -/
namespace DiskCovering.N27.Classification.CompactB15TenLayer
open Residual B15TenFinite B15TenAnnulus
open PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

abbrev Maps := 14767
abbrev States := 1832
abbrev Paths := 1167

def kind : Parser (Kind Paths) := do
  match ← nat with
  | 0 => return .legacy (← fin 574)
  | 1 => return .ordinary (← fin 1118)
  | 2 => return .path (← fin Paths)
  | _ => reject

def requiredPairs (d : Residual.Data) (center : Fin 27 → Fin 27) : List (Fin 27 × Fin 27) :=
  let facePairs (face : List ℕ) : List (Fin 27 × Fin 27) :=
    let vertices := (face.map fun v => center (CompactSourceMapImages.label v)).toFinset.sort (· ≤ ·)
    match vertices with
    | [a] => [(a, a)]
    | _ => vertices.flatMap fun a => vertices.filterMap fun b => if a < b then some (a, b) else none
  let withDuplicates := (B15TenFinite.faceArmRows d).foldl (fun acc f => facePairs f ++ acc) []
  ((withDuplicates.map toLex).toFinset.sort (· ≤ ·)).map ofLex

def source (paths : Fin Paths → ActualPathFarkas.Certificate 15) : Parser (Source Paths) := do
  let k ← kind
  let reverse ← bool
  let base ← fin 15
  let centers ← vector 27 (fin 27)
  let initial : Source Paths := ⟨k,⟨reverse,base,false,0⟩,centers,[]⟩
  pure { initial with required := requiredPairs (initial.data paths) centers }

structure State where
  word : Fin 2967
  ear : EarChoice
  chords : List (Fin 10 × Fin 10)
  bounded : chords.length < 14
  blocked : List ((Fin 10 × Fin 10) × Fin Maps)
  late : List (Fin Maps)

def state : Parser State := do
  let word ← fin 2967
  let ear ← option (fin 15)
  let chords ← list (pair (fin 10) (fin 10))
  if h : chords.length < 14 then
    let blocked ← list (pair (pair (fin 10) (fin 10)) (fin Maps))
    let late ← list (fin Maps)
    pure ⟨word,ear,chords,h,blocked,late⟩
  else reject

def document (paths : Fin Paths → ActualPathFarkas.Certificate 15) : Parser (Table Paths Maps States) := do
  let version ← nat
  if version ≠ 1 then reject else
    let sources ← vector Maps (source paths)
    let wordEarly ← vector 2967 (list (fin Maps))
    let sparse ← list (pair (pair (fin 2967) (fin 16)) (list (fin Maps)))
    let states ← vector States state
    let outer := sparse.foldl (fun rows r =>
      rows.modify r.1.1.val (fun row => row.set! r.1.2.val r.2))
      (Array.replicate 2967 (Array.replicate 16 ([] : List (Fin Maps))))
    let slots := (List.finRange States).foldl (fun rows i =>
      rows.modify (states i).word.val (fun row =>
        row.set! (earIndex (states i).ear).val (some i)))
      (Array.replicate 2967 (Array.replicate 16 (none : Option (Fin States))))
    pure {
      paths := paths
      source := sources
      wordEarly := wordEarly
      outerEarly := fun w e => (outer[w.val]?.getD #[])[e.val]?.getD []
      slot := fun w e => (slots[w.val]?.getD #[])[e.val]?.getD none
      word := fun i => (states i).word
      ear := fun i => (states i).ear
      chordCount := fun i => ⟨(states i).chords.length,(states i).bounded⟩
      chord := fun i j => (states i).chords.getD j.val (0,0)
      blocked := fun i => (states i).blocked
      late := fun i => (states i).late }

def empty (paths : Fin Paths → ActualPathFarkas.Certificate 15) : Table Paths Maps States := {
  paths := paths
  source := fun _ => ⟨.legacy 0,⟨false,0,false,0⟩,fun _ => 0,[]⟩
  wordEarly := fun _ => []
  outerEarly := fun _ _ => []
  slot := fun _ _ => none
  word := fun _ => 0
  ear := fun _ => none
  chordCount := fun _ => 0
  chord := fun _ _ => (0,0)
  blocked := fun _ => []
  late := fun _ => [] }

def decode (paths : Fin Paths → ActualPathFarkas.Certificate 15) (code : String) :=
  parseCompressed (document paths) code

end DiskCovering.N27.Classification.CompactB15TenLayer
