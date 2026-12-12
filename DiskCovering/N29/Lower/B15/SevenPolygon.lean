module

public import DiskCovering.N29.Lower.Classification.AnnularTriangle

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
open Geometry.Basic (cross)
open scoped BigOperators

/-- Seven arbitrary planar points, directed area and the sum of the seven actual squared sides. -/
theorem seven (z : Fin 7→Point) :
    (∑ i : Fin 7,cross (z i) (z (i+1)))/2≤(13/25)*∑ i : Fin 7,sqDist (z i) (z (i+1)) := by
  let E : ℝ:=
    (1/104:ℝ)*((104:ℝ)*(z 0).1+(-52:ℝ)*(z 1).1+(-25:ℝ)*(z 1).2+(-52:ℝ)*(z 6).1+(25:ℝ)*(z 6).2)^2+
    (1/104:ℝ)*((104:ℝ)*(z 0).2+(25:ℝ)*(z 1).1+(-52:ℝ)*(z 1).2+(-25:ℝ)*(z 6).1+(-52:ℝ)*(z 6).2)^2+
    (1/778648:ℝ)*((7487:ℝ)*(z 1).1+(-5408:ℝ)*(z 2).1+(-2600:ℝ)*(z 2).2+(-2079:ℝ)*(z 6).1+(2600:ℝ)*(z 6).2)^2+
    (1/778648:ℝ)*((7487:ℝ)*(z 1).2+(2600:ℝ)*(z 2).1+(-5408:ℝ)*(z 2).2+(-2600:ℝ)*(z 6).1+(-2079:ℝ)*(z 6).2)^2+
    (1/3237618384:ℝ)*((432432:ℝ)*(z 2).1+(-389324:ℝ)*(z 3).1+(-187175:ℝ)*(z 3).2+(-43108:ℝ)*(z 6).1+(187175:ℝ)*(z 6).2)^2+
    (1/3237618384:ℝ)*((432432:ℝ)*(z 2).2+(187175:ℝ)*(z 3).1+(-389324:ℝ)*(z 3).2+(-187175:ℝ)*(z 6).1+(-43108:ℝ)*(z 6).2)^2+
    (1/8669701600560:ℝ)*((20048705:ℝ)*(z 3).1+(-22486464:ℝ)*(z 4).1+(-10810800:ℝ)*(z 4).2+(2437759:ℝ)*(z 6).1+(10810800:ℝ)*(z 6).2)^2+
    (1/8669701600560:ℝ)*((20048705:ℝ)*(z 3).2+(10810800:ℝ)*(z 4).1+(-22486464:ℝ)*(z 4).2+(-10810800:ℝ)*(z 6).1+(2437759:ℝ)*(z 6).2)^2+
    (1/12941422878146360:ℝ)*((645499192:ℝ)*(z 4).1+(-1042532660:ℝ)*(z 5).1+(-501217625:ℝ)*(z 5).2+(397033468:ℝ)*(z 6).1+(501217625:ℝ)*(z 6).2)^2+
    (1/12941422878146360:ℝ)*((645499192:ℝ)*(z 4).2+(501217625:ℝ)*(z 5).1+(-1042532660:ℝ)*(z 5).2+(-501217625:ℝ)*(z 6).1+(397033468:ℝ)*(z 6).2)^2+
    (389777023/645499192:ℝ)*((1:ℝ)*(z 5).1+(-1:ℝ)*(z 6).1)^2+
    (389777023/645499192:ℝ)*((1:ℝ)*(z 5).2+(-1:ℝ)*(z 6).2)^2
  have pos : 0≤E:=by dsimp [E];positivity
  have eq : 52*(∑ i : Fin 7,sqDist (z i) (z (i+1)))-50*(∑ i : Fin 7,cross (z i) (z (i+1)))=E:=by
    norm_num [Fin.sum_univ_succ,E,sqDist,cross]; ring
  linarith only [eq,pos]
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars
