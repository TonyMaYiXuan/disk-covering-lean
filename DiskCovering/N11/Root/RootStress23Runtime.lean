module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N11.Root.RootStress23
meta import DiskCovering.N11.Root.RootStress23

@[expose] public section

/-! Recompile only the small function tables used by the finite stress gate.
Every body is obtained from its original provider and bound by kernel `rfl`.
Earlier continuous proofs and their checked artifacts remain reusable. -/
namespace DiskCovering.N11.RootStress23Runtime11

def sourceEdges : Candidate.Edge → Candidate.Node × Candidate.Node :=
  compiledBody% DiskCovering.N11.sourceEdges

@[csimp] theorem edges_eq : Candidate.edges = sourceEdges := rfl

def edgeOrbit : Candidate.Edge → Fin 23 :=
  compiledBody% RootStress23.edgeOrbit

@[csimp] theorem edgeOrbit_eq : RootStress23.edgeOrbit = edgeOrbit := rfl

def rowVertex : Fin 22 → Candidate.Node :=
  compiledBody% RootStress23.rowVertex

@[csimp] theorem rowVertex_eq : RootStress23.rowVertex = rowVertex := rfl

def rowComponent : Fin 22 → Fin 3 :=
  compiledBody% RootStress23.rowComponent

@[csimp] theorem rowComponent_eq : RootStress23.rowComponent = rowComponent := rfl

end DiskCovering.N11.RootStress23Runtime11
