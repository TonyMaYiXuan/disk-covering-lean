module

public import DiskCovering.N27.Lower.B17.Area.Data01
meta import DiskCovering.N27.Lower.B17.Area.Data01
public import DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows
meta import DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block003

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload003 keys003 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload003 keys003 accepted
theorem original_keys : certified.val.map Prod.fst = keys003 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload003 keys003 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block003
end

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block004

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload004 keys004 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload004 keys004 accepted
theorem original_keys : certified.val.map Prod.fst = keys004 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload004 keys004 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block004
end

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block005

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload005 keys005 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload005 keys005 accepted
theorem original_keys : certified.val.map Prod.fst = keys005 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload005 keys005 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block005
end
