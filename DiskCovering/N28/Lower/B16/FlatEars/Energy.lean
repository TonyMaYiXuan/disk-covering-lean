module

public import DiskCovering.N28.Lower.B16.FlatEars.Data
meta import DiskCovering.N28.Lower.B16.FlatEars.Data

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatEars
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.FlatNetwork DiskCovering.N28.Lower.B16.FlatPlacement

private def proposal (k : Fin 3) := Exact.Certificate.CompactData.parse (packet k) (readResponse 82)
private def response (k : Fin 3) := (proposal k).getD ⟨0,[],#[],#[]⟩

/-- One exact dominance check on the full angular simplex for each of the
three genuine ear graphs. -/
private theorem checked : ∀ k : Fin 3,
    (proposal k).isSome=true ∧ (network (corners k) (weights k)).check (response k)=true := by
  native_decide

theorem exclude {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {k : Fin 3}
    (P : Placement C (corners k)) (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) : False :=
  P.excluded hn hp hU (weights k) (response k) (checked k).2

end DiskCovering.N28.Lower.B16.FlatEars
