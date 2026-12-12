module

public import DiskCovering.N27.Lower.B17.Area.Data00
meta import DiskCovering.N27.Lower.B17.Area.Data00
public import DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows
meta import DiskCovering.N27.Lower.Residual.Area.HermitianSchurRows

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block000

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload000 keys000 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload000 keys000 accepted
theorem original_keys : certified.val.map Prod.fst = keys000 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload000 keys000 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block000
end

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block001

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload001 keys001 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload001 keys001 accepted
theorem original_keys : certified.val.map Prod.fst = keys001 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload001 keys001 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block001
end

section
namespace DiskCovering.N27.Lower.B17.Area.Signed17.Block002

theorem accepted : Residual.Area.HermitianSchurRows.accepts payload002 keys002 = true := by native_decide
def certified : Residual.Area.HermitianRows.Block := Residual.Area.HermitianSchurRows.checked payload002 keys002 accepted
theorem original_keys : certified.val.map Prod.fst = keys002 :=
  Residual.Area.HermitianSchurRows.accepted_keys payload002 keys002 accepted

end DiskCovering.N27.Lower.B17.Area.Signed17.Block002
end
