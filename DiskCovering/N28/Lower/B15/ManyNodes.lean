module

public import DiskCovering.N28.Lower.Classification.PatchDegrees
public import DiskCovering.N28.Lower.Classification.PatchBits
public import DiskCovering.N28.Lower.B15.WholePorts
public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyNodes
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
abbrev Node := Fin 13
abbrev Tile := Finset Node
abbrev Triple := Node × Node × Node
def corners (t : Triple) : Tile := {t.1,t.2.1,t.2.2}
def site (i : Node) : Site := siteAt (30+i.val)
@[instance_reducible] def tileOrder : LinearOrder Tile := LinearOrder.lift' (fun f : Tile=>f.sort (·≤·)) (by
  intro a b he
  simpa using congrArg List.toFinset he)

def series (Y : Finset Tile) : List Tile :=
  letI : LinearOrder Tile := tileOrder
  Y.sort (@LE.le Tile tileOrder.toLE)
theorem series_set (Y : Finset Tile) : (series Y).toFinset=Y := by
  simp only [series, Finset.sort_toFinset]

end DiskCovering.N28.Lower.B15.ManyNodes
