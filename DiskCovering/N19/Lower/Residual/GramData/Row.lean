module

public import DiskCovering.N19.Lower.Residual.HalfCapacityData
public import DiskCovering.N19.Lower.Residual.SourceModel
public import DiskCovering.N19.Lower.Residual.PartitionData
public import DiskCovering.N19.Lower.Residual.RoleBinding

@[expose] public section

namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon

structure Row where
  input : DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input
  geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData

def Row.check (r : Row) : Bool :=
  r.input.check &&
    (DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check r.geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines r.input.rows &&
      (DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox r.geometry r.input &&
        (DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry r.geometry && DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes r.input)))

def Row.Accepts (r : Row) : Prop :=
  r.input.check = true ∧
    DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check r.geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines r.input.rows = true ∧
    DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox r.geometry r.input = true ∧
    DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry r.geometry = true ∧
    DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes r.input = true

theorem Row.sound {r : Row} (h : r.check = true) : r.Accepts := by
  simpa only [Row.check, Row.Accepts, Bool.and_eq_true] using h

def Row.checkBuilt (r : Row) : Bool :=
  r.input.check &&
    (DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox r.geometry r.input &&
      (DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry r.geometry && DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes r.input))

theorem Row.sound_of_built {r : Row}
    (hrows : r.input.rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build r.geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines)
    (h : r.checkBuilt = true) : r.Accepts := by
  have hs : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check r.geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines r.input.rows = true := by
    simp [DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check, hrows]
  have hb : r.input.check = true ∧
      DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox r.geometry r.input = true ∧
      DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry r.geometry = true ∧
      DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes r.input = true := by
    simpa only [Row.checkBuilt, Bool.and_eq_true] using h
  exact ⟨hb.1, hs, hb.2.1, hb.2.2.1, hb.2.2.2⟩

end DiskCovering.N19.Lower.Residual.GramData.Hexagon
