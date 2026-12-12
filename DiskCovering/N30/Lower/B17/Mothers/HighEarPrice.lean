module

public import DiskCovering.N30.Lower.B17.Mothers.RadialEar
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B17.Mothers.RadialEar
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.HighEarPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.OriginalEars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def rates : DiskCovering.N30.Lower.B17.Mothers.RadialEar.Profile 4:=
  ⟨3.9,0.21,12.18,0.54,3.4285,3.438,4.823,![(0,1.9244),(0.9,2.7842),(2.4,4.2667),(10,11.8538)]⟩
abbrev floorR:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.floorR
abbrev tax:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.tax rates
abbrev taxQ:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.taxQ rates
abbrev base:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.base rates
abbrev marked:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.marked rates
abbrev line:=DiskCovering.N30.Lower.B17.Mothers.RadialEar.line rates

theorem regular_checked : checkAt (fine:=true) (t:=base) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
theorem marked_checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=marked) false taxQ 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
theorem lines_checked : ∀i,0≤(line i).quad ∧ cutTree (line i) 15 0 32768=true:=by native_decide

theorem radial_checked : DiskCovering.N30.Lower.B17.Mothers.RadialEar.tree rates 34 floorR rates.roof 0 0.5654=true:=by native_decide

theorem cut {a b : Point} {t d x y : ℝ} (G : EarGeometry a b t d) (lx : (floorR:ℝ)≤x) (ly : (floorR:ℝ)≤y)
    (product : x*y=((q:ℝ)*length a)*((q:ℝ)*length b))
    (square : 4*d^2=(x-y)^2+4*x*y*(Real.sin (t/2))^2) :
    12.18*t-4.823-tax (y^2)≤cross a b/(2*upperRadius^2)-chordCapacity 0.54 d:=by
  simpa only [rates,tax,Rat.cast_ofScientific] using
    DiskCovering.N30.Lower.B17.Mothers.RadialEar.cut rates (by norm_num [rates]) (by norm_num [rates,q,upperRadiusQ]) (by norm_num [rates,DiskCovering.N30.Lower.B17.Mothers.RadialEar.floorR,q,upperRadiusQ]) lines_checked radial_checked G lx ly product square

end
end DiskCovering.N30.Lower.B17.Mothers.HighEarPrice
