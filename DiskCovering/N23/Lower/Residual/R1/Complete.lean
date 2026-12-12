module

public import DiskCovering.N23.Lower.Residual.R1.UncappedComplete
public import DiskCovering.N23.Lower.Residual.R1.Capped

@[expose] public section

/-! Complete actual B14 eight-shallow single-deep exclusion. The cap
count split is made on the original cover, and both branches retain its
same centers, original faces, witnesses and responsibility arcs. -/
namespace DiskCovering.N23.Lower.Residual.R1

open DiskCovering.N23.Lower.Classification

theorem b14_single_deep_excludes (D : StrictVoronoiCover)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0) : False := by
  by_cases hc : D.capCount=0
  · exact uncapped_excludes D hB hs hd hq hc
  · exact Capped.excludes D hB hs hd hq (Nat.pos_of_ne_zero hc)

end DiskCovering.N23.Lower.Residual.R1
