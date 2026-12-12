module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarCut
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarCut

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarCut

def units : List ℤ:=[19313179144,18766593308,18505775947,16559472670,15159262985,12597210995,9833144660,9833144660,9833144660,9833144660]
def cost (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key):ℚ:=(units.getD k.val 0:ℤ)/((2:ℚ)^32)
set_option maxRecDepth 200000 in
theorem checked : ∀k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key,checkAll DiskCovering.N30.Lower.B17.FullStars.FullStarRates.oneEar k (cost k)=true:=by native_decide

end DiskCovering.N30.Lower.B17.FullStars.FullStarCut
