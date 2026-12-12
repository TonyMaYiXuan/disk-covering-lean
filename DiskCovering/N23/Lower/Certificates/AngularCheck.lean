module

public import DiskCovering.N23.Lower.Certificates.AngularSource
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular

open Exact.Root.IntegerDifferenceClosure

def orderEdges (s : Source) : List Edge :=
  (List.range s.boundary).flatMap fun i =>
    (List.range i).map fun j => ⟨i, j, 0⟩

def edges (s : Source) (windows : List Window) : List Edge :=
  orderEdges s ++ windows.map Window.toEdge

def closed (s : Source) (windows : List Window) : Array (Array ℤ) :=
  run (B := s.boundary) angleDenominator (edges s windows)

def checkWindows (s : Source) (windows : List Window) : Bool :=
  s.check && decide (0 < s.boundary) && windows.all (Window.check s) &&
  decide (∃ i : Fin s.boundary,
    matrixGet (angleDenominator : ℤ) (closed s windows) i i < 0)

def check (record : Record) : Bool := checkWindows record.source record.windows

def CertifiedSource (s : Source) : Prop :=
  ∃ record : Record, check record = true ∧ record.source = s

end DiskCovering.N23.Lower.Certificates.AreaCertificate.Angular
