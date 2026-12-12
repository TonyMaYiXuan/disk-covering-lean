module

public import DiskCovering.Energy.Graph.PhysicalGram
public import DiskCovering.N27.Root.Constants
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Area.B14Part
open Geometry.Basic (cross length)

def triangleQ : ℚ := 12990381057/10000000000
def lowerQ : ℚ := 30323/10000

def cycleEdges (count first : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (first+i, first+(i+1)%count)

def faces (strip : Bool) (word : List Nat) : List (List Nat) :=
  let k := word.length + (if strip then 2 else 0)
  (List.range (word.length + (if strip then 1 else 0))).flatMap fun i =>
    let owner := (word.take i).sum
    let shellA := 28+i%k
    let shellB := 28+(i+1)%k
    [shellA,shellB,14+owner%14] :: (List.range (word.getD i 0)).map fun j =>
      let u := 14+(owner+j)%14
      let v := 14+(owner+j+1)%14
      if strip then [u,v,shellB] else [shellB,u,v]

def rods (strip : Bool) (word : List Nat) : List (Nat × Nat) :=
  let k := word.length + (if strip then 2 else 0)
  let boundary := (List.range 14).flatMap fun i => [(i,14+i),(i,14+(i+1)%14)]
  boundary ++ ((faces strip word).zipIdx.flatMap fun f => f.1.map fun v => (28+k+f.2,v))

def labels (e : Energy.Graph.Physical.Edge 80) : Nat × Nat := (e.1.val,e.2.val)

noncomputable def polygon (count first : Nat) (z : Nat → Point) : ℝ :=
  ((cycleEdges count first).map (fun e => cross (z e.1) (z e.2))).sum/2

end DiskCovering.N27.Lower.B14.Area.B14Part
