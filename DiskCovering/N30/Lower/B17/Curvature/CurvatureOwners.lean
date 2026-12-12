module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarOne
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarCut
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarOne

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners
open FullStars.FullStarRates
def rate:Rate:={curvatureOne with transfer:=[0,-4394,-4394,0,0]}
def rows:List (List ℚ):=[[(6889614653889/2684354560000:ℚ),(7415436541389/2684354560000:ℚ),(3670380479757/1342177280000:ℚ),(12997/5000:ℚ),(3368968354757/1342177280000:ℚ),(6052674155139/2684354560000:ℚ),(6052671740139/2684354560000:ℚ),(6052671921389/2684354560000:ℚ),(3026329997257/1342177280000:ℚ),(100/1:ℚ)],[(6025851028023/2684354560000:ℚ),(6551672915523/2684354560000:ℚ),(404812333353/167772160000:ℚ),(3056973808699/1342177280000:ℚ),(21883/10000:ℚ),(5188910529273/2684354560000:ℚ),(5188908114273/2684354560000:ℚ),(5188908295523/2684354560000:ℚ),(648612046081/335544320000:ℚ),(100/1:ℚ)],[(42247/10000:ℚ),(2966603649283/671088640000:ℚ),(11791739015257/2684354560000:ℚ),(11428689299007/2684354560000:ℚ),(11188914765257/2684354560000:ℚ),(5251826105441/1342177280000:ℚ),(5251824897941/1342177280000:ℚ),(2625912494283/671088640000:ℚ),(10503638050257/2684354560000:ℚ),(100/1:ℚ)]]
def price (i:Fin 3) (k:FullStars.FullStarPolygon.Key):ℚ:=(rows.getD i.val []).getD k.val 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem ordinary:∀k,FullStars.FullStarSwitch.checkAll rate k (price 0 k)=true:=by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem neighbor:∀k,FullStars.FullStarNeighbor.checkAll rate k (price 1 k)=true:=by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cut:∀k,FullStars.FullStarCut.checkAll rate k (price 2 k)=true:=by native_decide
end DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners
