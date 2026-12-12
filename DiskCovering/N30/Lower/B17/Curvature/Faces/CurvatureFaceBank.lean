module

public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block000
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block001
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block002
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block003
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block004
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block005
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block006
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block007
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block008
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block009
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block010
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block011
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block012
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block013
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block014
public import DiskCovering.N30.Lower.B17.Curvature.Faces.Block015

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank
def all:=Exact.Certificate.IndexedBlocks.flattenCheckedLists FullStars.Faces.FullFaceGrid.check [DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank0.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank1.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank2.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank3.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank4.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank5.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank6.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank7.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank8.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank9.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank10.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank11.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank12.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank13.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank14.rows,DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank15.rows]
theorem checked (q:FullStars.Faces.FullFaceGrid.Price) (mem:q∈all.val):FullStars.Faces.FullFaceGrid.check q=true:=List.all_eq_true.mp all.property q mem
def coreMaximum:ℤ:=5626295213
def rimMaximum:ℤ:=3888573233
def credit:List ℤ:=[-623110030,218204990,98724059,-482155487,-865794741,-1962214828,-1962218692,-1962218402,-1962237485]
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank
