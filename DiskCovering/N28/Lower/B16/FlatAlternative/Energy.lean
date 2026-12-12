module

public import DiskCovering.N28.Lower.B16.FlatAlternative.Data
public import DiskCovering.N28.Lower.Classification.FlatNetwork
public import DiskCovering.N28.Lower.B16.FlatPlacement
meta import DiskCovering.N28.Lower.B16.FlatAlternative.Data
meta import DiskCovering.N28.Lower.B16.FlatPlacement

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatAlternative
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open Classification.FlatNetwork Exact.Certificate.CompactData Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.Energy.Simplex.SignedCircleCertificate

abbrev anchor := DiskCovering.N28.Lower.B16.FlatPlacement.anchor
abbrev center := DiskCovering.N28.Lower.B16.FlatPlacement.center
abbrev witness := DiskCovering.N28.Lower.B16.FlatPlacement.witness
abbrev rim := DiskCovering.N28.Lower.B16.FlatPlacement.rim
abbrev edge := DiskCovering.N28.Lower.B16.FlatPlacement.edge corners
abbrev network := DiskCovering.N28.Lower.B16.FlatPlacement.network corners weights

def proposal := Exact.Certificate.CompactData.parse packet (readResponse 82)
def response := proposal.getD ⟨0,[],#[],#[]⟩

/-- The negative off-diagonal terms are paid for by the diagonal on the
whole nonnegative simplex. The fixed row certificate uses scaling one. -/
private theorem checked : proposal.isSome = true ∧ network.check response = true := by native_decide

def circle := network.circle response

theorem excludes (z : Fin 82 → Point) (g u : Fin 16 → ℝ) (phase : ℝ)
    (hgu : CappedTurns circle g u) (hpoint : ∀ i, z (anchor i) = boundaryPoint (phase+u i))
    (hrod : ∀ e, sqDist (z (edge e).1) (z (edge e).2) ≤ upperRadius^2) : False :=
  network.exclude response checked.2 z g u phase hgu hpoint hrod

theorem exclude_placement {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ}
    (P : DiskCovering.N28.Lower.B16.FlatPlacement.Placement C corners) (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) : False :=
  P.excluded hn hp hU weights response checked.2

end DiskCovering.N28.Lower.B16.FlatAlternative
