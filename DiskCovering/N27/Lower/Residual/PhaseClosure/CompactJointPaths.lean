module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch

@[expose] public section

/-! One compact route representation for B16 and B17.

Stored witnesses are whole-center routes and lists of their original
negative-cycle occurrences. The route table is shared across all packets.
Auxiliary faces, all rod IDs, directed nodes, weights, difference rows and
negative budgets are reconstructed in Lean. The original path checker and
JointPathExclusion.check still verify every resulting physical obligation.
No cheap derived arm or coefficient is stored once per source or packet.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPaths
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

def label (v : Nat) : Fin 27 := if h : v < 27 then ⟨v,h⟩ else 0

structure CenterRoute (B : Nat) where
  left : Fin B
  right : Fin B
  centers : List (Fin 27)
  deriving DecidableEq

inductive RawRule (B : Nat) where
  | path (route : CenterRoute B)
  | gap (index : Fin B)
  | nonnegative (index : Fin B)

def pair (a b : Fin 27) : Fin 27 × Fin 27 := (min a b,max a b)

def CenterRoute.edges {B : Nat} (r : CenterRoute B) : List (Fin 27 × Fin 27) :=
  (r.centers.zip r.centers.tail).map fun ab => pair ab.1 ab.2

def RawRule.edges {B : Nat} : RawRule B → List (Fin 27 × Fin 27)
  | .path r => r.edges
  | .gap _ | .nonnegative _ => []

def packetEdges {B : Nat} (rules : List (RawRule B)) : List (Fin 27 × Fin 27) :=
  ((((rules.flatMap RawRule.edges).map toLex).toFinset.sort (· ≤ ·)).map ofLex)

def facesOf (edges : List (Fin 27 × Fin 27)) : Array (List (Fin 27)) :=
  (edges.map fun ab => [ab.1,ab.2]).toArray

def auxiliary (B : Nat) (faces : Array (List (Fin 27))) : Data :=
  let geometry : Geometry := ⟨B,27,faces.toList.map (List.map Fin.val)⟩
  ⟨geometry,List.replicate geometry.rods.length 1,geometry.rods.length,false⟩

def faceRecipe : List (Fin 27) → Recipe 27
  | [a] => .point a
  | [a,b] => .pair a b
  | [a,b,c] => .face a b c
  | _ => .point 0

def faceEdge (faces : Array (List (Fin 27))) (a b : Fin 27) : Bool :=
  decide (a ≠ b) && faces.any (fun f => decide (a ∈ f ∧ b ∈ f))

def graph (B : Nat) (faces : Array (List (Fin 27))) : Target B 27 :=
  ⟨fun i => label i.val,faceEdge faces⟩

def edgeIndex (edge : Fin 27 × Fin 27) (edges : List (Fin 27 × Fin 27)) :
    Option Nat :=
  (edges.zipIdx).foldl (fun found ei => match found with
    | some i => some i
    | none => if ei.1=edge then some ei.2 else none) none

/-- A center edge becomes the two arms of its one actual pair witness. -/
def CenterRoute.nodes {B : Nat} (r : CenterRoute B)
    (edges : List (Fin 27 × Fin 27)) : Option (List Vertex) := do
  let first ← r.centers.head?
  let parts ← (r.centers.zip r.centers.tail).mapM fun ab => do
    let i ← edgeIndex (pair ab.1 ab.2) edges
    pure [.inl (.face i), .inr ab.2.val]
  pure ([.inl (.anchor r.left.val), .inr first.val] ++ parts.flatten ++
    [.inl (.anchor r.right.val)])

def armFor (d : Data) (a b : Vertex) : Option (d.Rod × Bool) :=
  (List.finRange d.geometry.rods.length).foldl (fun found i => match found with
    | some arm => some arm
    | none =>
        if d.geometry.endpoints i=(a,b) then some (i,false)
        else if d.geometry.endpoints i=(b,a) then some (i,true) else none) none

/-- Every reconstructed directed arm is resolved against the literal
original auxiliary rod list. A missing arm rejects the entire packet. -/
def pathFromNodes (d : Data) (vertices : List Vertex) : Option (Path d) := do
  let arms ← (vertices.zip vertices.tail).mapM fun ab => armFor d ab.1 ab.2
  let nodes := vertices.toArray
  let edges := arms.toArray
  if h : nodes.size=edges.size+1 then
    pure {
      steps := edges.size
      node := fun i => nodes[i.val]'(by rw [h]; exact i.isLt)
      arm := fun i => (edges[i.val]'i.isLt).1
      reversed := fun i => (edges[i.val]'i.isLt).2 }
  else none

def CenterRoute.compile {B : Nat} (r : CenterRoute B)
    (edges : List (Fin 27 × Fin 27)) :
    Option (DiskCovering.N27.Lower.Residual.RoutedMomentPhaseBatch.Route B (auxiliary B (facesOf edges))) := do
  if h : 1 ≤ r.centers.length ∧ r.centers.length ≤ 4 then
    let route ← pathFromNodes (auxiliary B (facesOf edges)) (← r.nodes edges)
    pure ⟨r.left,r.right,SourcePathDomain.Cyclic.steps r.left r.right,
      ⟨r.centers.length-1,by omega⟩,route⟩
  else none

def RawRule.compile {B : Nat} (r : RawRule B)
    (edges : List (Fin 27 × Fin 27)) :
    Option (DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.Rule B (auxiliary B (facesOf edges))) :=
  match r with
  | .path q => do return .path (← q.compile edges)
  | .gap i => some (.gap i)
  | .nonnegative i => some (.nonnegative i)

structure Packet (n : Nat) where
  faces : Array (List (Fin 27))
  rules : List (DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.Rule (n+1) (auxiliary (n+1) faces))

def compile (n : Nat) (raw : List (RawRule (n+1))) : Option (Packet n) := do
  let edges := packetEdges raw
  let rules ← raw.mapM fun r => r.compile edges
  pure ⟨facesOf edges,rules⟩

def parseCenterRoute (B : Nat) : Parser (CenterRoute B) := do
  let left ← fin B
  let right ← fin B
  let centers ← list (fin 27)
  if 1 ≤ centers.length ∧ centers.length ≤ 4 then pure ⟨left,right,centers⟩ else reject

def parseRawRule (B : Nat) (pool : Array (CenterRoute B)) : Parser (RawRule B) := do
  match ← nat with
  | 0 =>
      let i ← nat
      match pool[i]? with
      | some r => pure (.path r)
      | none => reject
  | 1 => return .gap (← fin B)
  | 2 => return .nonnegative (← fin B)
  | _ => reject

def parsePackets (n : Nat) : Parser (Array (Packet n)) := do
  let pool ← array (parseCenterRoute (n+1))
  let raw ← array (list (parseRawRule (n+1) pool))
  let packets ← raw.toList.mapM fun rules =>
    match compile n rules with
    | some p => pure p
    | none => reject
  pure packets.toArray

namespace Packet

def data {n : Nat} (p : Packet n) : Data := auxiliary (n+1) p.faces

def target {n : Nat} (p : Packet n) : Target (n+1) 27 := graph (n+1) p.faces

def transport {n : Nat} (p : Packet n) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport.Certificate p.data p.target (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame 0 false) where
  center := label
  face := fun f => faceRecipe (p.faces[f]?.getD [])

def check {n : Nat} (p : Packet n) : Bool :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion.check p.data p.rules && p.transport.check

theorem excluded {n : Nat} (p : Packet n) (hB : n+1=16 ∨ n+1=17)
    (hc : p.check=true) : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded p.target := by
  intro R C hcount l actual outer reverse mapping realization
  have h := Bool.and_eq_true_iff.mp hc
  exact DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.path hB p.data p.rules h.1 p.transport h.2
    C hcount actual outer reverse mapping realization

end Packet

def decode (n : Nat) (text : String) : Option (Array (Packet n)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.parse (parsePackets n) text

def check (n : Nat) (text : String) : Bool :=
  match decode n text with
  | none => false
  | some packets => packets.toList.all Packet.check

theorem check_sound {n : Nat} (text : String) (hB : n+1=16 ∨ n+1=17)
    (hc : check n text=true) :
    ∃ packets, decode n text=some packets ∧
      ∀ p ∈ packets.toList, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded p.target := by
  unfold check at hc
  cases hd : decode n text with
  | none => simp [hd] at hc
  | some packets =>
    rw [hd] at hc
    refine ⟨packets,rfl,?_⟩
    intro p hp R C hcount l actual outer reverse mapping realization
    exact p.excluded hB (List.all_eq_true.mp hc p hp) C hcount actual outer reverse
      mapping realization



end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPaths
