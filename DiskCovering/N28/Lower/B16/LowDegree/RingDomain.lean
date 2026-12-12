module

public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.Census
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Census
public import DiskCovering.N28.Lower.Classification.WordKey
public import DiskCovering.N28.Lower.B16.LowDegree.PaidRings
public import DiskCovering.N28.Lower.Classification.AnnularCensus
meta import DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.Census
meta import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Census
meta import DiskCovering.N28.Lower.Classification.WordKey
meta import DiskCovering.N28.Lower.B16.LowDegree.PaidRings

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.RingDomain
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Classification.ActualCentral Classification.AnnularReading Classification.AnnularCensus
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

def rem9 : List (List Nat) := [
  [0,2,2,2,2,2,2,2,2],
  [1,1,2,2,2,2,2,2,2],
  [1,2,1,2,2,2,1,2,3],
  [1,2,1,2,2,2,2,1,3],
  [1,2,1,2,2,2,2,2,2],
  [1,2,2,1,2,2,2,1,3],
  [1,2,2,1,2,2,2,2,2],
  [1,2,2,2,1,2,2,2,2]]
def rem10 : List (List Nat) := [
  [0,1,1,2,2,2,2,2,2,2],
  [0,1,2,1,2,2,2,2,2,2],
  [0,1,2,2,1,2,2,2,2,2],
  [0,1,2,2,2,1,2,2,2,2],
  [0,1,2,2,2,2,1,2,2,2],
  [0,1,2,2,2,2,2,1,2,2],
  [0,1,2,2,2,2,2,2,1,2],
  [0,2,0,2,2,2,2,2,2,2],
  [0,2,1,1,2,2,2,2,2,2],
  [0,2,1,2,1,2,1,2,2,3],
  [0,2,1,2,1,2,2,1,2,3],
  [0,2,1,2,1,2,2,1,3,2],
  [0,2,1,2,1,2,2,2,1,3],
  [0,2,1,2,1,2,2,2,2,2],
  [0,2,1,2,1,3,1,2,2,2],
  [0,2,1,2,2,1,2,1,2,3],
  [0,2,1,2,2,1,2,1,3,2],
  [0,2,1,2,2,1,2,2,1,3],
  [0,2,1,2,2,1,2,2,2,2],
  [0,2,1,2,2,1,3,1,2,2],
  [0,2,1,2,2,2,1,2,1,3],
  [0,2,1,2,2,2,1,2,2,2],
  [0,2,1,2,2,2,1,3,1,2],
  [0,2,1,2,2,2,2,1,1,3],
  [0,2,1,2,2,2,2,1,2,2],
  [0,2,1,2,2,2,2,2,0,3],
  [0,2,1,2,2,2,2,2,1,2],
  [0,2,1,3,1,2,1,2,2,2],
  [0,2,1,3,1,2,2,1,2,2],
  [0,2,2,0,2,2,2,2,2,2],
  [0,2,2,1,1,2,2,2,1,3],
  [0,2,2,1,1,2,2,2,2,2],
  [0,2,2,1,2,1,2,1,2,3],
  [0,2,2,1,2,1,2,1,3,2],
  [0,2,2,1,2,1,2,2,1,3],
  [0,2,2,1,2,1,2,2,2,2],
  [0,2,2,1,2,1,3,1,2,2],
  [0,2,2,1,2,2,1,1,2,3],
  [0,2,2,1,2,2,1,2,1,3],
  [0,2,2,1,2,2,1,2,2,2],
  [0,2,2,1,2,2,2,1,1,3],
  [0,2,2,1,2,2,2,1,2,2],
  [0,2,2,1,2,2,2,2,0,3],
  [0,2,2,2,0,2,2,2,2,2],
  [0,2,2,2,1,1,2,2,1,3],
  [0,2,2,2,1,1,2,2,2,2],
  [0,2,2,2,1,2,1,1,2,3],
  [0,2,2,2,1,2,1,2,1,3],
  [0,2,2,2,1,2,1,2,2,2],
  [0,2,2,2,1,2,2,1,1,3],
  [0,2,2,2,1,2,2,2,0,3],
  [0,2,2,2,2,0,2,2,2,2],
  [0,2,2,2,2,1,1,2,1,3],
  [0,2,2,2,2,1,2,1,1,3],
  [0,3,1,2,1,2,1,2,1,3],
  [1,1,1,1,2,2,2,2,2,2],
  [1,1,1,2,1,2,2,1,2,3],
  [1,1,1,2,1,2,2,2,1,3],
  [1,1,1,2,1,2,2,2,2,2],
  [1,1,1,2,1,3,1,2,2,2],
  [1,1,1,2,2,1,2,1,2,3],
  [1,1,1,2,2,1,2,2,1,3],
  [1,1,1,2,2,1,2,2,2,2],
  [1,1,1,2,2,1,3,1,2,2],
  [1,1,1,2,2,2,1,2,1,3],
  [1,1,1,2,2,2,1,2,2,2],
  [1,1,1,2,2,2,2,1,1,3],
  [1,1,2,1,1,2,2,1,2,3],
  [1,1,2,1,1,2,2,2,1,3],
  [1,1,2,1,1,2,2,2,2,2],
  [1,1,2,1,2,1,2,1,2,3],
  [1,1,2,1,2,1,2,1,3,2],
  [1,1,2,1,2,1,2,2,1,3],
  [1,1,2,1,2,1,2,2,2,2],
  [1,1,2,1,2,1,2,3,1,2],
  [1,1,2,1,2,1,3,1,2,2],
  [1,1,2,1,2,1,3,2,1,2],
  [1,1,2,1,2,2,1,1,2,3],
  [1,1,2,1,2,2,1,1,3,2],
  [1,1,2,1,2,2,1,2,1,3],
  [1,1,2,1,2,2,1,2,2,2],
  [1,1,2,1,2,2,1,3,1,2],
  [1,1,2,1,2,2,2,1,1,3],
  [1,1,2,1,2,2,2,1,2,2],
  [1,1,2,1,2,2,2,2,1,2],
  [1,1,2,1,2,3,1,1,2,2],
  [1,1,2,1,3,1,1,2,2,2],
  [1,1,2,1,3,1,2,1,2,2],
  [1,1,2,2,1,1,2,2,1,3],
  [1,1,2,2,1,1,2,2,2,2],
  [1,1,2,2,1,2,1,2,1,3],
  [1,1,2,2,1,2,1,2,2,2],
  [1,1,2,2,1,2,2,1,1,3],
  [1,1,2,2,1,2,2,1,2,2],
  [1,1,2,2,2,1,1,2,2,2],
  [1,2,1,2,1,2,1,2,1,3],
  [1,2,1,2,1,2,1,2,2,2],
  [1,2,1,2,1,2,2,1,2,2],
  [1,2,1,2,2,1,2,1,2,2]]
def rem11 : List (List Nat) := [
  [0,0,2,1,2,1,2,2,2,2,2],
  [0,0,2,1,2,2,1,2,2,2,2],
  [0,0,2,1,2,2,2,1,2,2,2],
  [0,0,2,1,2,2,2,2,1,2,2],
  [0,0,2,1,2,2,2,2,2,1,2],
  [0,0,2,2,1,2,1,2,2,2,2],
  [0,0,2,2,1,2,2,1,2,2,2],
  [0,0,2,2,1,2,2,2,1,2,2],
  [0,0,2,2,2,1,2,1,2,2,2],
  [0,1,1,1,1,2,2,2,2,2,2],
  [0,1,1,1,2,1,2,2,2,2,2],
  [0,1,1,1,2,2,1,2,2,2,2],
  [0,1,1,1,2,2,2,1,2,2,2],
  [0,1,1,1,2,2,2,2,1,2,2],
  [0,1,1,1,2,2,2,2,2,1,2],
  [0,1,1,1,2,2,2,2,2,2,1],
  [0,1,1,2,0,2,2,2,2,2,2],
  [0,1,1,2,1,1,2,2,2,2,2],
  [0,1,1,2,1,2,1,2,2,1,3],
  [0,1,1,2,1,2,1,2,2,2,2],
  [0,1,1,2,1,2,2,1,2,1,3],
  [0,1,1,2,1,2,2,1,2,2,2],
  [0,1,1,2,1,2,2,2,1,2,2],
  [0,1,1,2,1,2,2,2,2,1,2],
  [0,1,1,2,1,2,2,2,2,2,1],
  [0,1,1,2,2,1,1,2,2,2,2],
  [0,1,1,2,2,1,2,1,2,1,3],
  [0,1,1,2,2,1,2,1,2,2,2],
  [0,1,1,2,2,1,2,2,1,2,2],
  [0,1,1,2,2,1,2,2,2,1,2],
  [0,1,1,2,2,1,2,2,2,2,1],
  [0,1,1,2,2,2,1,1,2,2,2],
  [0,1,1,2,2,2,1,2,1,2,2],
  [0,1,1,2,2,2,1,2,2,1,2],
  [0,1,1,2,2,2,1,2,2,2,1],
  [0,1,1,2,2,2,2,1,1,2,2],
  [0,1,1,2,2,2,2,1,2,1,2],
  [0,1,1,2,2,2,2,1,2,2,1],
  [0,1,1,2,2,2,2,2,1,1,2],
  [0,1,1,2,2,2,2,2,1,2,1],
  [0,1,1,2,2,2,2,2,2,0,2],
  [0,1,1,2,2,2,2,2,2,1,1],
  [0,1,2,0,2,1,2,2,2,2,2],
  [0,1,2,0,2,2,1,2,2,2,2],
  [0,1,2,0,2,2,2,1,2,2,2],
  [0,1,2,0,2,2,2,2,1,2,2],
  [0,1,2,0,2,2,2,2,2,1,2],
  [0,1,2,1,1,1,2,2,2,2,2],
  [0,1,2,1,1,2,1,2,2,2,2],
  [0,1,2,1,1,2,2,1,2,2,2],
  [0,1,2,1,1,2,2,2,1,2,2],
  [0,1,2,1,1,2,2,2,2,1,2],
  [0,1,2,1,1,2,2,2,2,2,1],
  [0,1,2,1,2,0,2,2,2,2,2],
  [0,1,2,1,2,1,1,2,2,2,2],
  [0,1,2,1,2,1,2,1,2,1,3],
  [0,1,2,1,2,1,2,1,2,2,2],
  [0,1,2,1,2,1,2,2,1,1,3],
  [0,1,2,1,2,1,2,2,1,2,2],
  [0,1,2,1,2,1,2,2,2,1,2],
  [0,1,2,1,2,1,2,2,2,2,1],
  [0,1,2,1,2,2,0,2,2,2,2],
  [0,1,2,1,2,2,1,1,2,2,2],
  [0,1,2,1,2,2,1,2,1,1,3],
  [0,1,2,1,2,2,1,2,1,2,2],
  [0,1,2,1,2,2,1,2,2,1,2],
  [0,1,2,1,2,2,1,2,2,2,1],
  [0,1,2,1,2,2,2,0,2,2,2],
  [0,1,2,1,2,2,2,1,1,2,2],
  [0,1,2,1,2,2,2,1,2,1,2],
  [0,1,2,1,2,2,2,1,2,2,1],
  [0,1,2,1,2,2,2,2,0,2,2],
  [0,1,2,1,2,2,2,2,1,1,2],
  [0,1,2,1,2,2,2,2,1,2,1],
  [0,1,2,1,2,2,2,2,2,0,2],
  [0,1,2,2,0,2,2,1,2,2,2],
  [0,1,2,2,0,2,2,2,1,2,2],
  [0,1,2,2,0,2,2,2,2,1,2],
  [0,1,2,2,1,1,2,1,2,2,2],
  [0,1,2,2,1,1,2,2,1,2,2],
  [0,1,2,2,1,1,2,2,2,1,2],
  [0,1,2,2,1,1,2,2,2,2,1],
  [0,1,2,2,1,2,1,1,2,2,2],
  [0,1,2,2,1,2,1,2,1,1,3],
  [0,1,2,2,1,2,1,2,1,2,2],
  [0,1,2,2,1,2,1,2,2,1,2],
  [0,1,2,2,1,2,1,2,2,2,1],
  [0,1,2,2,1,2,2,0,2,2,2],
  [0,1,2,2,1,2,2,1,1,2,2],
  [0,1,2,2,1,2,2,1,2,1,2],
  [0,1,2,2,1,2,2,1,2,2,1],
  [0,1,2,2,1,2,2,2,0,2,2],
  [0,1,2,2,1,2,2,2,1,1,2],
  [0,1,2,2,1,2,2,2,2,0,2],
  [0,1,2,2,2,0,2,2,1,2,2],
  [0,1,2,2,2,0,2,2,2,1,2],
  [0,1,2,2,2,1,1,2,1,2,2],
  [0,1,2,2,2,1,1,2,2,1,2],
  [0,1,2,2,2,1,2,1,1,2,2],
  [0,1,2,2,2,1,2,1,2,1,2],
  [0,1,2,2,2,1,2,2,0,2,2],
  [0,1,2,2,2,1,2,2,1,1,2],
  [0,1,2,2,2,1,2,2,2,0,2],
  [0,1,2,2,2,2,0,2,2,1,2],
  [0,1,2,2,2,2,1,1,2,1,2],
  [0,1,2,2,2,2,1,2,1,1,2],
  [0,1,2,2,2,2,1,2,2,0,2],
  [0,1,2,2,2,2,2,0,2,1,2],
  [0,1,2,2,2,2,2,1,1,1,2],
  [0,1,2,2,2,2,2,1,2,0,2],
  [0,1,3,1,2,1,2,1,2,1,2],
  [0,2,0,2,1,1,2,2,2,2,2],
  [0,2,0,2,1,2,1,2,2,2,2],
  [0,2,0,2,1,2,2,1,2,2,2],
  [0,2,0,2,1,2,2,2,1,2,2],
  [0,2,0,2,1,2,2,2,2,1,2],
  [0,2,0,2,2,1,1,2,2,2,2],
  [0,2,0,2,2,1,2,1,2,2,2],
  [0,2,0,2,2,1,2,2,1,2,2],
  [0,2,0,2,2,2,1,1,2,2,2],
  [0,2,1,1,1,1,2,2,2,2,2],
  [0,2,1,1,1,2,1,2,2,1,3],
  [0,2,1,1,1,2,1,2,2,2,2],
  [0,2,1,1,1,2,2,1,2,1,3],
  [0,2,1,1,1,2,2,1,2,2,2],
  [0,2,1,1,1,2,2,2,1,2,2],
  [0,2,1,1,1,2,2,2,2,1,2],
  [0,2,1,1,1,3,1,2,1,2,2],
  [0,2,1,1,2,0,2,2,2,2,2],
  [0,2,1,1,2,1,1,2,2,1,3],
  [0,2,1,1,2,1,1,2,2,2,2],
  [0,2,1,1,2,1,2,1,2,1,3],
  [0,2,1,1,2,1,2,1,2,2,2],
  [0,2,1,1,2,1,2,1,3,1,2],
  [0,2,1,1,2,1,2,2,1,1,3],
  [0,2,1,1,2,1,2,2,1,2,2],
  [0,2,1,1,2,1,2,2,2,0,3],
  [0,2,1,1,2,1,2,2,2,1,2],
  [0,2,1,1,2,1,3,1,2,1,2],
  [0,2,1,1,2,2,0,2,2,2,2],
  [0,2,1,1,2,2,1,1,2,2,2],
  [0,2,1,1,2,2,1,2,1,1,3],
  [0,2,1,1,2,2,1,2,1,2,2],
  [0,2,1,1,2,2,1,2,2,1,2],
  [0,2,1,1,2,2,2,0,2,2,2],
  [0,2,1,1,2,2,2,1,1,2,2],
  [0,2,1,1,2,2,2,1,2,1,2],
  [0,2,1,1,2,2,2,2,0,2,2],
  [0,2,1,1,2,2,2,2,1,1,2],
  [0,2,1,1,3,1,1,2,1,2,2],
  [0,2,1,1,3,1,1,2,2,1,2],
  [0,2,1,1,3,1,2,1,2,1,2],
  [0,2,1,2,0,2,1,2,2,2,2],
  [0,2,1,2,0,2,2,1,2,1,3],
  [0,2,1,2,0,2,2,1,2,2,2],
  [0,2,1,2,1,1,1,2,2,1,3],
  [0,2,1,2,1,1,1,2,2,2,2],
  [0,2,1,2,1,1,2,1,2,1,3],
  [0,2,1,2,1,1,2,1,2,2,2],
  [0,2,1,2,1,1,2,2,1,1,3],
  [0,2,1,2,1,1,2,2,1,2,2],
  [0,2,1,2,1,1,2,2,2,0,3],
  [0,2,1,2,1,1,2,2,2,1,2],
  [0,2,1,2,1,1,3,0,2,2,2],
  [0,2,1,2,1,1,3,1,1,2,2],
  [0,2,1,2,1,1,3,1,2,1,2],
  [0,2,1,2,1,2,0,2,2,2,2],
  [0,2,1,2,1,2,1,1,2,1,3],
  [0,2,1,2,1,2,1,1,2,2,2],
  [0,2,1,2,1,2,1,1,3,1,2],
  [0,2,1,2,1,2,1,2,1,1,3],
  [0,2,1,2,1,2,1,2,1,2,2],
  [0,2,1,2,1,2,1,2,2,0,3],
  [0,2,1,2,1,2,1,2,2,1,2],
  [0,2,1,2,1,2,1,3,0,2,2],
  [0,2,1,2,1,2,2,0,2,2,2],
  [0,2,1,2,1,2,2,0,3,1,2],
  [0,2,1,2,1,2,2,1,1,1,3],
  [0,2,1,2,1,2,2,1,1,2,2],
  [0,2,1,2,1,2,2,1,2,0,3],
  [0,2,1,2,1,2,2,1,2,1,2],
  [0,2,1,2,1,2,2,2,0,2,2],
  [0,2,1,2,1,3,0,2,2,1,2],
  [0,2,1,2,2,0,2,1,2,2,2],
  [0,2,1,2,2,0,2,2,1,2,2],
  [0,2,1,2,2,0,2,2,2,1,2],
  [0,2,1,2,2,1,1,1,2,2,2],
  [0,2,1,2,2,1,1,2,1,1,3],
  [0,2,1,2,2,1,1,2,1,2,2],
  [0,2,1,2,2,1,1,2,2,1,2],
  [0,2,1,2,2,1,2,0,2,2,2],
  [0,2,1,2,2,1,2,1,1,1,3],
  [0,2,1,2,2,1,2,1,1,2,2],
  [0,2,1,2,2,1,2,2,0,2,2],
  [0,2,1,2,2,2,1,1,1,2,2],
  [0,2,1,2,2,2,1,2,0,2,2],
  [0,2,2,0,2,2,0,2,2,2,2],
  [0,2,2,0,2,2,1,1,2,2,2],
  [0,2,2,0,2,2,1,2,1,2,2],
  [0,2,2,0,2,2,2,0,2,2,2],
  [0,2,2,1,1,1,1,2,2,2,2],
  [0,2,2,1,1,1,2,1,2,1,3],
  [0,2,2,1,1,1,2,1,2,2,2],
  [0,2,2,1,1,1,2,2,1,2,2],
  [0,2,2,1,1,2,1,1,2,1,3],
  [0,2,2,1,1,2,1,1,2,2,2],
  [0,2,2,1,1,2,1,2,1,1,3],
  [0,2,2,1,1,2,1,2,1,2,2],
  [0,2,2,1,1,2,1,2,2,0,3],
  [0,2,2,1,1,2,2,0,2,2,2],
  [0,2,2,1,1,2,2,1,1,2,2],
  [0,2,2,1,2,1,1,1,2,1,3],
  [0,2,2,1,2,1,1,1,2,2,2],
  [0,2,2,1,2,1,1,2,1,1,3],
  [0,2,2,1,2,1,1,2,1,2,2],
  [0,2,2,1,2,1,2,1,1,1,3],
  [0,2,2,2,1,1,1,1,2,1,3],
  [0,2,2,2,1,1,1,1,2,2,2],
  [0,2,2,2,1,1,1,2,1,1,3],
  [0,2,2,2,1,1,2,1,1,1,3],
  [0,2,2,2,1,2,1,1,1,1,3],
  [1,1,1,1,1,1,2,2,2,2,2],
  [1,1,1,1,1,2,1,2,2,1,3],
  [1,1,1,1,1,2,1,2,2,2,2],
  [1,1,1,1,1,2,1,3,1,2,2],
  [1,1,1,1,1,2,2,1,2,1,3],
  [1,1,1,1,1,2,2,1,2,2,2],
  [1,1,1,1,2,1,1,2,2,1,3],
  [1,1,1,1,2,1,1,2,2,2,2],
  [1,1,1,1,2,1,1,3,1,2,2],
  [1,1,1,1,2,1,2,1,2,1,3],
  [1,1,1,1,2,1,2,1,2,2,2],
  [1,1,1,1,2,1,2,1,3,1,2],
  [1,1,1,1,2,1,2,2,1,1,3],
  [1,1,1,1,2,1,2,2,1,2,2],
  [1,1,1,1,2,1,2,2,2,1,2],
  [1,1,1,1,2,1,3,1,1,2,2],
  [1,1,1,1,2,2,1,1,2,2,2],
  [1,1,1,1,2,2,1,2,1,1,3],
  [1,1,1,1,2,2,1,2,1,2,2],
  [1,1,1,2,1,1,1,2,2,1,3],
  [1,1,1,2,1,1,1,2,2,2,2],
  [1,1,1,2,1,1,2,1,2,1,3],
  [1,1,1,2,1,1,2,1,2,2,2],
  [1,1,1,2,1,1,2,1,3,1,2],
  [1,1,1,2,1,1,2,2,1,1,3],
  [1,1,1,2,1,1,2,2,1,2,2],
  [1,1,1,2,1,1,2,2,2,1,2],
  [1,1,1,2,1,1,3,1,1,2,2],
  [1,1,1,2,1,1,3,1,2,1,2],
  [1,1,1,2,1,2,1,1,2,1,3],
  [1,1,1,2,1,2,1,1,2,2,2],
  [1,1,1,2,1,2,1,1,3,1,2],
  [1,1,1,2,1,2,1,2,1,1,3],
  [1,1,1,2,1,2,1,2,1,2,2],
  [1,1,1,2,1,2,1,2,2,1,2],
  [1,1,1,2,1,2,2,1,1,1,3],
  [1,1,1,2,1,2,2,1,1,2,2],
  [1,1,1,2,2,1,1,1,2,2,2],
  [1,1,1,2,2,1,1,2,1,1,3],
  [1,1,1,2,2,1,1,2,1,2,2],
  [1,1,2,1,1,2,1,1,2,1,3],
  [1,1,2,1,1,2,1,1,2,2,2],
  [1,1,2,1,1,2,1,2,1,1,3],
  [1,1,2,1,1,2,1,2,1,2,2],
  [1,1,2,1,1,2,1,2,2,1,2],
  [1,1,2,1,1,2,2,1,1,2,2],
  [1,1,2,1,2,1,1,2,1,2,2],
  [1,1,2,1,2,1,2,1,1,2,2],
  [1,1,2,1,2,1,2,1,2,1,2]]
def remaining (k : Nat) := if k=9 then rem9 else if k=10 then rem10 else rem11
def weak (k : Nat) : List (List Nat) := if k=9 then DiskCovering.N28.Lower.B16.LowDegree.WeakNine.sourceWords else if k=10 then DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.keyGroups.flatten else DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.keyGroups.flatten
def wordIndex (xs : List (List Nat)) := lookupIndex pack4 xs
private def weak9Index := wordIndex (weak 9)
private def paid9Index := wordIndex (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words 9)
private def rest9Index := wordIndex (remaining 9)
private def paid10Index := wordIndex (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words 10)
private def rest10Index := wordIndex (remaining 10)
private def paid11Index := wordIndex (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words 11)
private def rest11Index := wordIndex (remaining 11)
attribute [irreducible] weak9Index paid9Index rest9Index paid10Index rest10Index paid11Index rest11Index

private def route9 (w : List Nat) : Bool :=
  (present (keys:=weak 9) pack4 weak9Index w ||
   present (keys:=DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words 9) pack4 paid9Index w) ||
   present (keys:=remaining 9) pack4 rest9Index w

private theorem s9_0 : slice 16 9 0 route9=true := by native_decide
private theorem s9_1 : slice 16 9 1 route9=true := by native_decide
private theorem s9_2 : slice 16 9 2 route9=true := by native_decide
private theorem s9_3 : slice 16 9 3 route9=true := by native_decide
private theorem nineSlices : ∀ a∈digits,slice 16 9 a route9=true := by
  intro a ha
  simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h | h | h | h
  · exact h.symm ▸ s9_0
  · exact h.symm ▸ s9_1
  · exact h.symm ▸ s9_2
  · exact h.symm ▸ s9_3

private def digitsOf (k n : Nat) := List.ofFn fun i : Fin k=>Classification.WordKey.digit k n i.val

/-- The large weak-ring traversal has already determined the canonical word.
Only its 542 or 2836 surviving keys need a full-ring price or a patch search. -/
private def afterWeak (k : Nat) (paid : Array {w // w∈(DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words k).toFinset})
    (rest : Array {w // w∈(remaining k).toFinset}) (key : Nat) : Bool :=
  let w:=digitsOf k key
  present (keys:=DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words k) pack4 paid w || present (keys:=remaining k) pack4 rest w

private theorem tenRest : Unmarked10.Census.residual.all (afterWeak 10 paid10Index rest10Index)=true :=by native_decide
private theorem elevenRest : Unmarked11.Census.residual.all (afterWeak 11 paid11Index rest11Index)=true :=by native_decide

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {k : Nat} [NeZero k]

theorem original (A : Frame d σ C) (h16 : C.count=16) (hk : A.rim.size=k) (width : k=9 ∨ k=10 ∨ k=11)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) (span : ∀ i,A.advance i≤3)
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius) {x : Fin 28} (hx : x∉unitBoundaryCells d)
    (hd : (neighbors d x).card=4 ∨ (neighbors d x).card=5) :
    ∃ (rev : Bool) (S : Reading k A.rim.size rev),word A S∈remaining k := by
  have restOf {rev : Bool} (S : Reading k A.rim.size rev)
      (ip : Array {w // w∈(DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words k).toFinset})
      (ir : Array {w // w∈(remaining k).toFinset})
      (co : afterWeak k ip ir (DiskCovering.N28.Lower.Energy.Area.BandWords.appendDigits "" (word A S))=true) :
      word A S∈remaining k := by
    have eq : digitsOf k (DiskCovering.N28.Lower.Energy.Area.BandWords.appendDigits "" (word A S))=word A S := by
      unfold digitsOf word
      apply congrArg List.ofFn
      funext i
      exact Classification.WordKey.of_digits _ (fun j=>by have:=span (S.map j);omega) i
    unfold afterWeak at co
    rw [eq] at co
    rcases Bool.or_eq_true_iff.mp co with paid|rest
    · exact (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.excludes S (by omega) h16 Q ho hn hu.le hx hd
        (present_mem (keys:=DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words k) pack4 ip paid)).elim
    · exact present_mem (keys:=remaining k) pack4 ir rest
  rcases width with rfl|rfl|rfl
  · obtain ⟨rev,S,h⟩ := Classification.AnnularCensus.physical A h16 (by decide) hk Q ho hn hu span
      (by intro h; omega) route9 nineSlices
    rcases Bool.or_eq_true_iff.mp h with pay|rest
    · rcases Bool.or_eq_true_iff.mp pay with u|p
      · exact (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.advance_excludes A S h16 (by decide) Q ho hn hu.le hx hd
          (present_mem (keys:=weak 9) pack4 weak9Index u)).elim
      · exact (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.excludes S (by decide) h16 Q ho hn hu.le hx hd
          (present_mem (keys:=DiskCovering.N28.Lower.B16.LowDegree.PaidRings.words 9) pack4 paid9Index p)).elim
    · exact ⟨rev,S,present_mem (keys:=remaining 9) pack4 rest9Index rest⟩
  · obtain ⟨rev,S,hs⟩:=Unmarked10.Census.remaining A h16 hk Q ho hn hu span hx hd
    exact ⟨rev,S,restOf S paid10Index rest10Index (List.all_eq_true.mp tenRest _ hs)⟩
  · obtain ⟨rev,S,hs⟩:=Unmarked11.Census.remaining A h16 hk Q ho hn hu span hx hd
    exact ⟨rev,S,restOf S paid11Index rest11Index (List.all_eq_true.mp elevenRest _ hs)⟩
end
end DiskCovering.N28.Lower.B16.LowDegree.RingDomain
