module

public import DiskCovering.N19.Lower.Hexagon.HalfRowSemantics
public import DiskCovering.N19.Lower.Hexagon.HalfCapacityData

@[expose] public section

namespace DiskCovering.N19.Hexagon.HalfGeometryData

open HalfGeometryCertificate

structure Entry where
  input : HalfInput.Input
  geometry : SourceModel.GeometryData
  certificate : Certificate
  plan : HalfRowSemantics.Plan

def Entry.check (e : Entry) : Bool :=
  HalfGeometryCertificate.check e.input e.geometry e.certificate &&
    HalfRowSemantics.check e.input.rows e.geometry HalfCapacityData.lines e.plan

end DiskCovering.N19.Hexagon.HalfGeometryData
