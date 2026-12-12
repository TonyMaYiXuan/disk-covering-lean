module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank
public import DiskCovering.N27.Lower.Residual.PhaseClosure.JointPathExclusion
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual Residual.PhaseClosure.SourceGraphTransport Residual.SourcePathDomain Residual.PathDomain DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open Residual.PhaseClosure Residual.PhaseClosure.B17PrefixTransport Residual.PhaseClosure.JointPathExclusion

def owner (i : Fin 17) : Fin 27 := Residual.PhaseClosure.CanonicalOII.label i.val
def endpoint (a : Fin 17) (v : Fin 27) : Prop := v=owner a ∨ v=owner (Residual.SourcePathDomain.Cyclic.next a)
instance (a : Fin 17) (v : Fin 27) : Decidable (endpoint a v) := by unfold endpoint; infer_instance

abbrev Center := Fin 27
abbrev Anchor := Fin 17

structure Route where
  left : Anchor
  right : Anchor
  first : Center
  rest : List Center
  deriving DecidableEq, Repr

def last (a : Center) : List Center → Center
  | [] => a
  | h::t => last h t

def edgeMask (a b : Center) : Nat := if a=b then 0 else 2^(Residual.PhaseClosure.GraphBitset.index a b)
def chainMask (a : Center) : List Center → Nat
  | [] => 0
  | h::t => edgeMask a h ||| chainMask h t

def chainTest (m : Nat) (a : Center) : List Center → Bool
  | [] => true
  | h::t => Residual.PhaseClosure.GraphBitset.edge m a h && chainTest m h t

def Route.capIndex (p : Route) : Fin 4 := ⟨min 3 p.rest.length,by omega⟩
def Route.check (p : Route) (m : Nat) : Bool :=
  decide (p.rest.length ≤ 3 ∧ endpoint p.left p.first ∧ endpoint p.right (last p.first p.rest) ∧
    (Residual.SourcePathDomain.Cyclic.steps p.left p.right : ℚ)*radianGapCap<circumferenceLower-radianPathCap p.capIndex) &&
    chainTest m p.first p.rest

inductive Step where
  | path (p : Route)
  | gap (a : Anchor)
  | order (a : Anchor)
  deriving DecidableEq, Repr

def Step.row : Step → Edge 17
  | .path p => upperEdge p.left p.right (radianPathCap p.capIndex)
  | .gap a => upperEdge a (Residual.SourcePathDomain.Cyclic.next a) radianGapCap
  | .order a => ⟨Residual.SourcePathDomain.Cyclic.next a,a,if (Residual.SourcePathDomain.Cyclic.next a).val<a.val then Residual.PhaseClosure.B16WordFarkas.circumferenceUpper else 0⟩

def Step.mask : Step → Nat
  | .path p => chainMask p.first p.rest
  | _ => 0

def Step.check (s : Step) (m : Nat) : Bool :=
  match s with
  | .path p => p.check m
  | _ => true

def needed : List Step → Nat
  | [] => 0
  | s::t => s.mask ||| needed t

def pay : List Step → ℚ
  | [] => 0
  | s::t => s.row.upper+pay t

def walk (m : Nat) (u v : Anchor) : List Step → Bool
  | [] => decide (u=v)
  | s::t => (decide (u=s.row.source) && s.check m) && walk m s.row.target v t

def certified (ss : List Step) : Bool :=
  match ss with
  | [] => false
  | s::_ => walk (needed ss) s.row.source s.row.source ss && decide (pay ss<0)

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.PathCycle
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure Residual.PhaseClosure.CompactSourcesCodec

def readRoute : Parser Route := do
  let a ← fin 17
  let b ← fin 17
  let first ← fin 27
  let rest ← list (fin 27)
  if rest.length≤3 then pure ⟨a,b,first,rest⟩ else reject

def routes (text : String) : Option (List Route) := parse (list readRoute) text

def readStep (pool : Array Route) : Parser Step := do
  let k ← nat
  if h : k<17 then return .gap ⟨k,h⟩
  if h : k<34 then return .order ⟨k-17,by omega⟩
  match pool[k-34]? with
    | some p => return .path p
    | none => reject

def decodeRows (pool : Array Route) (text : String) : Option (List (List Step)) :=
  parse (list (list (readStep pool))) text

end DiskCovering.N27.Lower.B17.Posterior.PathCycle
end
