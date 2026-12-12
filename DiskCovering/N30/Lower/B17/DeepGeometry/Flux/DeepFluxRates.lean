module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxPayment

@[expose] public section
namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open B18.K9.Shell.Ears.NinePath.Ring
structure Rates where
  area : Tile→Int
  angle : Site→Int
  side : Site→ℚ

def originalRates (B : Payment) : Rates := ⟨areaWeight B,corner B,rebound B⟩
def ceiling (R : Rates) (t : Tile) := max 1 (R.area t)
def coversRow (R : Rates) (f : FacePayment) (r : B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) : Bool :=
  let h:ℚ:=ceiling R f.tile
  let side (i : Site) (s w k : ℤ) :=
    (R.angle i:ℚ)≤h*(w:ℚ)/10000 ∧ (s:ℚ)+R.side i≤h*(k:ℚ)/40000
  decide (f.x≠f.y ∧ f.x≠f.z ∧ f.y≠f.z ∧ side f.x f.a r.wx r.kx ∧
    side f.y f.b r.wy r.ky ∧ side f.z f.c r.wz r.kz)

end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
