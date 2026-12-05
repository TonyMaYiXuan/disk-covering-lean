module

public import DiskCovering.N19.Lower.Hexagon.HalfCapacityData
public import DiskCovering.N19.Lower.Hexagon.SourceModel
public import DiskCovering.N19.Lower.Hexagon.PartitionData
public import DiskCovering.N19.Lower.Hexagon.RoleBinding

@[expose] public section

namespace DiskCovering.N19.Hexagon.GramData

structure Row where
  input : HalfInput.Input
  geometry : SourceModel.GeometryData

def Row.check (r : Row) : Bool :=
  r.input.check &&
    (SourceModel.check r.geometry HalfCapacityData.lines r.input.rows &&
      (SourceModel.checkBox r.geometry r.input &&
        (SourceModel.checkGeometry r.geometry && RoleBinding.checkInput PartitionData.boxes r.input)))

def Row.Accepts (r : Row) : Prop :=
  r.input.check = true ∧
    SourceModel.check r.geometry HalfCapacityData.lines r.input.rows = true ∧
    SourceModel.checkBox r.geometry r.input = true ∧
    SourceModel.checkGeometry r.geometry = true ∧
    RoleBinding.checkInput PartitionData.boxes r.input = true

theorem Row.sound {r : Row} (h : r.check = true) : r.Accepts := by
  simpa only [Row.check, Row.Accepts, Bool.and_eq_true] using h

def Row.checkBuilt (r : Row) : Bool :=
  r.input.check &&
    (SourceModel.checkBox r.geometry r.input &&
      (SourceModel.checkGeometry r.geometry && RoleBinding.checkInput PartitionData.boxes r.input))

theorem Row.sound_of_built {r : Row}
    (hrows : r.input.rows = SourceModel.build r.geometry HalfCapacityData.lines)
    (h : r.checkBuilt = true) : r.Accepts := by
  have hs : SourceModel.check r.geometry HalfCapacityData.lines r.input.rows = true := by
    simp [SourceModel.check, hrows]
  have hb : r.input.check = true ∧
      SourceModel.checkBox r.geometry r.input = true ∧
      SourceModel.checkGeometry r.geometry = true ∧
      RoleBinding.checkInput PartitionData.boxes r.input = true := by
    simpa only [Row.checkBuilt, Bool.and_eq_true] using h
  exact ⟨hb.1, hs, hb.2.1, hb.2.2.1, hb.2.2.2⟩

end DiskCovering.N19.Hexagon.GramData
