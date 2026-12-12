module

public import DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate
meta import DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate

@[expose] public section

/-! Only two rational cosine intervals; the adjacent E/J source is reused. -/
namespace DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity

def certificate : DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate.Certificate where
  minimumCos := ⟨81661910647519513/100000000000000000,
    40830955323759757/50000000000000000⟩
  splitCos := ⟨68454710592868867/100000000000000000,
    17113677648217217/25000000000000000⟩

theorem certificate_checked : DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate.check certificate=true := by
  native_decide

noncomputable section

theorem radius_gt_third {p : Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hδmin : 1-10*(gapCap : ℝ)≤δ) (hδhalf : δ≤1/2) :
    (1/3 : ℝ)<length p :=
  DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate.radius_gt_third certificate_checked hquad hδmin hδhalf

theorem radius_gt_twice {p : Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hδcut : 13/50≤δ) (hδhalf : δ≤1/2) :
    2*U<length p :=
  DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate.radius_gt_twice certificate_checked hquad hδcut hδhalf

theorem old_side_radius_lt_third :
    U*(radialT U (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.side.anchor : ℝ)-2)<1/3 :=
  DiskCovering.N23.Lower.Geometry.CapShallowRadiusCertificate.old_side_radius_lt_third certificate_checked

end
end DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput
