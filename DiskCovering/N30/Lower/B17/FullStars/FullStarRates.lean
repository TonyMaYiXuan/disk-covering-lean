module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarAccount
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarAccount

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarRates

structure Rate where
  flux : ℤ
  turn : ℤ
  mark : ℤ
  interface : ℤ
  angle : List ℤ
  polygon : List ℕ
  side : List ℕ
  transfer : List ℤ
  endpoint : ℤ
  curvature : ℤ
  degreeTilt : ℤ
  span : ℤ

def bare : Rate:=
  ⟨54000,813132,0,0,[-21897,-4630,1145,-29233,-53696,-68342,-127306,-199493,-199493,-199493],[51770,21627,0,0,367,0,6980,0,0,0],[12944,7442,0,0,222,0,5371,0,0,0],[319,-5026,-3019,-2871,0],0,0,0,0⟩

def oneEar : Rate:=
  ⟨54000,1040028,0,0,[11969,-1013,-3642,-38595,-65999,-122647,-199916,-199916,-199916,-199916],[35028,13462,0,0,0,0,0,0,0,0],[8758,4633,0,0,0,0,0,0,0,0],[-206,-3693,-3873,-2552,0],121494,0,0,0⟩

def marked : Rate:=
  ⟨90000,1080975,38570,8483,[-898,7824,7024,-11491,-32927,-73883,-300000,-300000,-300000,-300000],[20724,7118,0,0,13,0,0,0,0,0],[5182,2450,0,0,8,0,0,0,0,0],[-6702,-11868,-10712,120,-200000],122226,0,0,0⟩

def curvatureZero : Rate:=
  ⟨54000,856307,0,0,[-3781,4973,-2845,-2845,-55875,-58922,-60060,-59288,-56606],[27420,3554,0,0,3709,0,10355,6077,0],[6856,1223,0,0,2239,0,7968,5175,0],[],0,6000,-3020,-13234⟩

def curvatureOne : Rate:=
  ⟨54000,1036772,0,0,[-4434,5489,2195,-12043,-22829,-58320,-59398,-58566,-55825],[28615,3112,0,0,0,0,9415,4901,0],[7155,1071,0,0,0,0,7245,4173,0],[],119476,6000,-3086,-13183⟩

def Fee (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) := v.angle.getD k.val 0
def U (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) := v.polygon.getD k.val 0
def B (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) := v.side.getD k.val 0
def valid (r:Rate) := (List.finRange 10).all fun i=>
  decide (U r i*DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient i≤100000*B r i)
theorem checked : [bare,oneEar,marked,curvatureZero,curvatureOne].all valid=true:=by native_decide

end DiskCovering.N30.Lower.B17.FullStars.FullStarRates
