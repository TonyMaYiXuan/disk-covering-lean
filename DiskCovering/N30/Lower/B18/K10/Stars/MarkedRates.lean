module

public import DiskCovering.N30.Lower.B18.K10.Stars.Rates
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCut
meta import DiskCovering.N30.Lower.B18.K10.Stars.Rates
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarCut

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarMarkedRates
open B17.FullStars DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarRates
abbrev Marked:=Fin 2
def layer (i : Marked) : Layer:=![4,5] i
def adjacentUnits : Marked→List Int:=![[5739686246,7043944875,7414892755,6319833506,5596794305,5167401114,4763628993,6580354462,6580354462,6580354462],[5318997072,6901026272,7276956278,6160983122,5550577596,5097172123,6394468072,6394468072,6394468072,6394468072]]
def adjacent (i : Marked) (k : B17.FullStars.FullStarPolygon.Key) : ℚ:=(((adjacentUnits i).getD k.val 0):ℚ)/2^32
set_option maxRecDepth 200000 in
theorem adjacentChecked : ∀i : Marked,∀k : B17.FullStars.FullStarPolygon.Key,B17.FullStars.FullStarNeighbor.checkAll (rates (layer i)) k (adjacent i k)=true:=by native_decide
def doubleUnits : Marked→List Int:=![[12620262355,13917529181,13519658633,11624485703,10535072566,9935160646,9386809183,12080088166,12080088166,12080088166],[12096796142,13565128634,13271894344,11341514619,10418464859,9786253683,11748936318,11748936318,11748936318,11748936318]]
def double (i : Marked) (k : B17.FullStars.FullStarPolygon.Key) : ℚ:=(((doubleUnits i).getD k.val 0):ℚ)/2^32
set_option maxRecDepth 200000 in
theorem doubleChecked : ∀i : Marked,∀k : B17.FullStars.FullStarPolygon.Key,B17.FullStars.FullStarCut.checkAll (rates (layer i)) k (double i k)=true:=by native_decide
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarMarkedRates
