module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor

def units : List ℤ:=[11500559555,10005665991,10173120192,8938880641,8026553027,6289029591,4228473083,4228473083,4228473083,4228473083]
def cost (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key):ℚ:=(units.getD k.val 0:ℤ)/((2:ℚ)^32)
set_option maxRecDepth 200000 in
theorem checked : ∀k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key,checkAll DiskCovering.N30.Lower.B17.FullStars.FullStarRates.oneEar k (cost k)=true:=by native_decide

end DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor
