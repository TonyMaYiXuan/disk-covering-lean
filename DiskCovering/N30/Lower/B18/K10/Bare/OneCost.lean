module

public import DiskCovering.N30.Lower.B18.K10.Bare.OneUpper
public import DiskCovering.N30.Lower.B18.K10.Ears.Books

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

/-- The cut owner and the sixteen ordinary edges belong to the same disk as
both radial fans. The bound is independent of the position of the cut. -/
theorem cut_excludes {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
    (hm : M.diagram.m=30) (hb : M.diagram.B=18) (a : T.a=3) (b : T.b=5)
    (one : ears M.diagram=1) (plain : Ears.B18Actual.TenEarOriginal.Book false) (marked : Ears.B18Actual.TenEarOriginal.Book true) : False:=
  impossible_of_lower M hm hb T a b (Ears.B18Actual.TenEarOuter.physical_of_books M T.P T.whole hb one plain marked)

theorem unequal_single {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M)
    (hm : M.diagram.m=30) (hb : M.diagram.B=18) (a : T.a=3) (b : T.b=5)
    (one : ears M.diagram=1) : False :=
  cut_excludes M T hm hb a b one Ears.B18Actual.TenEarBooks.plain Ears.B18Actual.TenEarBooks.marked

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareOne
