module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepFinite
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages

@[expose] public section

namespace DiskCovering.N27.Classification.CompactB16OneDeepTables
open Residual B16OneDeepFinite
open PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

def source : Parser Source := do
  match ← nat with
  | 0 => return .plain (← fin 626)
  | 1 => return .path (← fin 5)
  | 2 => return .farkas (← fin 1752)
  | _ => reject

def clause : Parser Clause := do
  let word ← fin 3522
  let need ← list (pair (fin 10) (fin 10))
  let src ← source
  let reverse ← bool
  let shift ← fin 16
  let centerLabels ← list (fin 27)
  let centers := centerLabels.map Fin.val
  let images := CompactSourceMapImages.images src.data centers
  pure ⟨word,need,src,reverse,shift,centers,images⟩

structure Tables where
  clauses : Fin 7417 → Clause
  domains : Fin 3522 → List (Fin 7417)

def empty : Tables :=
  ⟨fun _ => ⟨0,[],.plain 0,false,0,[],[]⟩,fun _ => []⟩

def document : Parser Tables := do
  let version ← nat
  if version ≠ 1 then reject else
    return ⟨← vector 7417 clause,← vector 3522 (list (fin 7417))⟩

def decode (code : String) := parseCompressed document code

end DiskCovering.N27.Classification.CompactB16OneDeepTables
