module

public import DiskCovering.N27.Lower.Residual.ActualPathFarkas
public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary

@[expose] public section

/-! Shared typed representation of literal actual negative cycles.  Every path
keeps its original center, face and anchor labels. Unit weights and the complete
rod list are derived from the retained geometry; the complete path equations,
coefficient cancellation and strictly negative sum are checked in Lean. -/
namespace DiskCovering.N27.Lower.Residual.CompactActualPathFarkas
open DiskCovering.Geometry.Basic (length)
open PhaseClosure.CompactSourcesCodec DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
open DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.N27.Lower.Residual.SourcePathDomain

def node : Parser (Hub ⊕ Nat) := do
  match ← nat with
  | 0 => return .inl (.anchor (← nat))
  | 1 => return .inr (← nat)
  | 2 => return .inl (.face (← nat))
  | _ => reject

def path (d : Data) : Parser (Path d) := do
  let steps ← nat
  let nodes ← vector (steps+1) node
  let arms ← vector steps (fin d.geometry.rods.length)
  let reverses ← vector steps bool
  pure ⟨steps,nodes,arms,reverses⟩

def pairRule (B : Nat) (d : Data) : Parser (PairRule d B) := do
  return ⟨← fin B,← fin B,← fin 8,← path d⟩

def rule (B : Nat) (d : Data) : Parser (Rule d B) := do
  match ← nat with
  | 0 => return .adjacent (← fin B)
  | 1 => return .order (← fin B)
  | 2 => return .pair (← pairRule B d)
  | _ => reject

def entry (B : Nat) : Parser (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B) := do
  let N ← nat
  let faces ← list (list nat)
  let geometry : Geometry := ⟨B,N,faces⟩
  let rods := geometry.rods.length
  let data : Data := ⟨geometry,List.replicate rods 1,rods,false⟩
  let count ← nat
  let rules ← vector count (rule B data)
  pure ⟨data,count,rules⟩

def document (B : Nat) : Parser (List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B)) := do
  let version ← nat
  let owners ← nat
  if version ≠ 1 ∨ owners ≠ B then reject else list (entry B)

def decode (B : Nat) (code : String) := parseCompressed (document B) code

def check {B : Nat} (rows : List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B)) : Bool :=
  rows.all (fun c => c.check)

theorem checked_member {B : Nat} {rows : List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B)}
    (h : check rows=true) (c : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B) (hc : c∈rows) :
    c.check=true := List.all_eq_true.mp h c hc

theorem check_append {B : Nat} (a b : List (DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate B)) :
    check (a++b)=(check a && check b) := by simp only [check,List.all_append]

end DiskCovering.N27.Lower.Residual.CompactActualPathFarkas
