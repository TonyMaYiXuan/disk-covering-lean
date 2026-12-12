module

public import DiskCovering.N24.Lower.B15.Stride.LeafPrice
public import DiskCovering.N24.Lower.B15.Stride.CostCertified

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Rings

theorem excluded {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
    (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (L : Labels D C) (g : Core) (a : Action) (classified : (family D C L).image vertices=pattern g a)
    {index : ℕ} (entry : Rings.LayoutData.Layout.Data.stride[index]?=some (g.val*390625+digits 5 (widthAt D C H a))) : False := by
  obtain ⟨c,F,rep⟩:=actual_cell D C H hb a L g hr classified entry
  apply leaf_excludes F rep
  intro β
  exact RadialCost.sample c (Angular.labels β) (by simp [Angular.labels]) (fun i hi=>by
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hi;exact (β k).isLt) F.r F.s
    (fun i=>RadialCost.of_share (F.domain i) (F.radial i))
    (fun i=>by rw [F.radius_eq];exact RadialCost.clippedTop _)

end DiskCovering.N24.Lower.B15.Stride
