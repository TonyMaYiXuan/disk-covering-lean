module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block000
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance
variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
  {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

theorem first (paired : g≠.distinct) :
    DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial (P:=P)-DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 15-
      (2689227/500000)*(theta P g.gauge 15-1-DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.zeta H)≤1050511/1000000 := by
  simpa only [Block000.row,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,neg_div,neg_neg]
    using physical H Block000.row Block000.actual_check paired

theorem second (paired : g≠.distinct) :
    DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.radial (P:=P)-DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 15-
      (7740109/1000000)*(theta P g.gauge 15-1-DiskCovering.N25.Lower.B16.Plane.Contraction.Owner.zeta H)≤220073/200000 := by
  simpa only [Block001.row,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,neg_div,neg_neg]
    using physical H Block001.row Block001.actual_check paired

end DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
