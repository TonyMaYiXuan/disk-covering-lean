module

public import DiskCovering.N25.Lower.Classification.B16CoreChecks.Small
public import DiskCovering.N25.Lower.Classification.B16CoreChecks.Degree1
public import DiskCovering.N25.Lower.Classification.B16CoreChecks.Degree2
public import DiskCovering.N25.Lower.Classification.B16CoreChecks.Degree3
public import DiskCovering.N25.Lower.Classification.B16CoreChecks.Degree4

@[expose] public section

/-! All five actual shards, preserving the full classification domain. -/
namespace DiskCovering.N25.Lower.Classification.B16CoreChecks
open DiskCovering.N25.Lower.Classification.B16CoreModel DiskCovering.N25.Lower.Classification.B16CoreData

theorem actual_check : check actual = true :=
  assemble actual actual_shape degree0 degree1 degree2 degree3 degree4

theorem complete {M : Finset Edge} {N : Finset Nat}
    (hM : M ⊆ chordPool) (hN : N ⊆ Finset.range 8)
    (hcount : M.card + N.card = 8) (hdeep : 4 ≤ N.card)
    (hdegree : ShellDegree M) (hinc : GraphIncidences M N) :
    CatalogHit actual (cliqueFaces M N) :=
  sound actual actual_check hM hN hcount hdeep hdegree hinc

end DiskCovering.N25.Lower.Classification.B16CoreChecks
