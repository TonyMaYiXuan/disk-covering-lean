module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
def bareCaps : List ℤ:=[5756644229,7474789731,7963117355,6887529567,6069839529,5602831403,3885290115,2118887500,2118887500,2118887500]
def earCaps : List ℤ:=[12389244960,11449064714,11564511520,10208317548,9200751385,7261396160,4939710369,4939710369,4939710369,4939710369]
def cost (ear:Bool) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key):ℚ:=((if ear then earCaps else bareCaps).getD k.val 0:ℤ)/((2:ℚ)^32)
set_option maxRecDepth 200000 in
theorem checked : ∀e:Bool,∀k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key,
    checkAll (if e then DiskCovering.N30.Lower.B17.FullStars.FullStarRates.oneEar else DiskCovering.N30.Lower.B17.FullStars.FullStarRates.bare) k (cost e k)=true:=by native_decide
end DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
