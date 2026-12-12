module

public import DiskCovering.N27.Lower.B15.Elimination.Bundle02
meta import DiskCovering.N27.Lower.B15.Elimination.Bundle02
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensusData.Part00
meta import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensusData.Part00
public import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensusData.Part01
meta import DiskCovering.N27.Lower.B15.Elimination.TenSupportCensusData.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
def encoded : String := TenSupportCensusData.Residual.B15TenSupportCensus.Part0.encoded ++ TenSupportCensusData.Residual.B15TenSupportCensus.Part1.encoded ++ TenSupportCensusData.Residual.B15TenSupportCensus.Part2.encoded

def decoded : Option Table := Compact.decode encoded
def table : Table := decoded.getD ⟨#[],#[]⟩
def codes : Array Nat := table.codes
def orbits : Array Nat := table.orbits

theorem decode_check : decoded.isSome = true := by native_decide
theorem decoded_binding : decoded = some table :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec.some_getD decoded ⟨#[],#[]⟩ decode_check
theorem table_format : table.formatCheck = true := by native_decide


end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
