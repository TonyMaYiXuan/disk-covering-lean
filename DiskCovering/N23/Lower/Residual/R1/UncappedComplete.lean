module

public import DiskCovering.N23.Lower.Residual.R1.RootRange
public import DiskCovering.N23.Lower.Residual.R1.SixRoot
public import DiskCovering.N23.Lower.Residual.R1.SevenRoot
public import DiskCovering.N23.Lower.Residual.R1.EightWheel

@[expose] public section

/-! Complete cap-free exclusion in the original B14 single-deep parent.
All three degree branches consume the same cover and its actual collar.
The caller supplies no finite-model or geometric-realization premise. -/
namespace DiskCovering.N23.Lower.Residual.R1

open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
noncomputable section

theorem uncapped_excludes (D : StrictVoronoiCover)
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) : False := by
  let P : UncappedSource.Data D :=
    ⟨hB, D.centralBoundary_size.trans hs, hd, hq, hc⟩
  rcases root_degree_cases D hB hs hd hq with hm | hm | hm
  · exact SixRoot.excludes P hm
  · exact SevenRoot.excludes P hm
  · exact EightWheel.excludes D D.chosenOriginStar hB hs hd hq hc hm

end
end DiskCovering.N23.Lower.Residual.R1
