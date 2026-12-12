module

public import DiskCovering.N19.Lower.Residual.HalfRowSemantics
public import DiskCovering.N19.Lower.Residual.HalfCapacityData

@[expose] public section

namespace DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon

open DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate

structure Entry where
  input : DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input
  geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData
  certificate : Certificate
  plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan

def Entry.check (e : Entry) : Bool :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.check e.input e.geometry e.certificate &&
    DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check e.input.rows e.geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines e.plan

end DiskCovering.N19.Lower.Residual.HalfGeometryData.Hexagon
