module

public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepCoverage
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages

@[expose] public section

namespace DiskCovering.N27.Classification.CompactB15OneDeepTables
open Residual B15OneDeepFinite B15OneDeepCoverage B15OneDeepOuter
open PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

def localCut : Parser LocalFaceObstruction.Certificate := do
  let count ← nat
  let triangles ← vector count (vector 3 (fin 27))
  let boundary ← option (vector 4 (fin 27))
  pure ⟨count,triangles,boundary⟩

def clause {p : Nat} (paths : Fin p → Fin 2549) : Parser Clause := do
  let need ← list (pair (fin 27) (fin 27))
  match ← nat with
  | 0 =>
      let certificate ← localCut
      pure ⟨need,.«local» certificate⟩
  | 1 =>
      let source ← (do
        match ← nat with
        | 0 => return Source.ordinary (← fin 523)
        | 1 => return Source.path (paths (← fin p))
        | _ => reject)
      let reverse ← bool
      let shift ← fin 15
      let centerLabels ← list (fin 27)
      let centers := centerLabels.map Fin.val
      let images := CompactSourceMapImages.images source.data centers
      pure ⟨need,.energy ⟨source,reverse,shift,centers,images⟩⟩
  | _ => reject

def state (k : Nat) : Parser (State k) := do
  return ⟨← option (fin 15),← fin k,← nat,← nat⟩

def wordCover (k q : Nat) : Parser (WordCover k q) := do
  return ⟨← list (fin q),← list (pair (state k) (list (fin q)))⟩

structure Tables (k q words : Nat) where
  clauses : Fin q → Clause
  domains : Fin words → WordCover k q

def empty (k q words : Nat) : Tables k q words :=
  ⟨fun _ => ⟨[],.«local» ⟨0,Fin.elim0,none⟩⟩,fun _ => ⟨[],[]⟩⟩

def document {p : Nat} (k q words : Nat)
    (paths : Fin p → Fin 2549) : Parser (Tables k q words) := do
  let version ← nat
  let shell ← nat
  if version ≠ 1 ∨ shell ≠ k then reject else
    return ⟨← vector q (clause paths),← vector words (wordCover k q)⟩

def decode {p : Nat} (k q words : Nat)
    (paths : Fin p → Fin 2549) (code : String) :=
  parseCompressed (document k q words paths) code

end DiskCovering.N27.Classification.CompactB15OneDeepTables
