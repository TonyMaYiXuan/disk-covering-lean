module

public import DiskCovering.N29.Lower.B18.OffsetFarLower
public import DiskCovering.N29.Lower.B18.OffsetFarUpper

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
open Geometry.Circle.HarmonicCapTree

theorem upper_radial_checked : annularRun (rightHalf radialDomain) distanceDomain 47=true := by
  have split : ¬(distanceDomain.hi-distanceDomain.lo≤
      (rightHalf radialDomain).hi-(rightHalf radialDomain).lo) := by
    norm_num [distanceDomain,radialDomain,rightHalf,Geometry.Circle.HarmonicCapTree.midpoint]
  apply Bool.or_eq_true_iff.mpr
  right
  change (if decide (distanceDomain.hi-distanceDomain.lo≤
      (rightHalf radialDomain).hi-(rightHalf radialDomain).lo) then _ else
    annularRun (rightHalf radialDomain) (leftHalf distanceDomain) 46 &&
      annularRun (rightHalf radialDomain) (rightHalf distanceDomain) 46)=true
  simp only [decide_eq_false_iff_not.mpr split,Bool.false_eq_true,ite_false,
    upper_radial_lower_distance,upper_radial_upper_distance,Bool.and_self]

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
