module

public import DiskCovering.N27.Lower.PhaseClosure.FiniteExitBank
public import DiskCovering.N27.Lower.PhaseClosure.JointPathExclusion

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle

open Classification Residual Residual.SourceGraphTransport Residual.SourcePathDomain PathDomain RelativeBoundaryAngle PolarChordDistance
open PhaseClosure B17PrefixTransport JointPathExclusion

def owner (i : Fin 17) : Fin 27 := CanonicalOII.label i.val
def endpoint (a : Fin 17) (v : Fin 27) : Prop := v=owner a ∨ v=owner (Cyclic.next a)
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

def edgeMask (a b : Center) : Nat := if a=b then 0 else 2^(GraphBitset.index a b)
def chainMask (a : Center) : List Center → Nat
  | [] => 0
  | h::t => edgeMask a h ||| chainMask h t

def chainTest (m : Nat) (a : Center) : List Center → Bool
  | [] => true
  | h::t => GraphBitset.edge m a h && chainTest m h t

def Route.capIndex (p : Route) : Fin 4 := ⟨min 3 p.rest.length,by omega⟩
def Route.check (p : Route) (m : Nat) : Bool :=
  decide (p.rest.length ≤ 3 ∧ endpoint p.left p.first ∧ endpoint p.right (last p.first p.rest) ∧
    (Cyclic.steps p.left p.right : ℚ)*radianGapCap<circumferenceLower-radianPathCap p.capIndex) &&
    chainTest m p.first p.rest

inductive Step where
  | path (p : Route)
  | gap (a : Anchor)
  | order (a : Anchor)
  deriving DecidableEq, Repr

def Step.row : Step → Edge 17
  | .path p => upperEdge p.left p.right (radianPathCap p.capIndex)
  | .gap a => upperEdge a (Cyclic.next a) radianGapCap
  | .order a => ⟨Cyclic.next a,a,if (Cyclic.next a).val<a.val then B16WordFarkas.circumferenceUpper else 0⟩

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

end DiskCovering.N27.Posterior.PathCycle
