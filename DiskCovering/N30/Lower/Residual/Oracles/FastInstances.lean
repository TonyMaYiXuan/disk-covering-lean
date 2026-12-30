module

public import DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness
public import DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness
public import DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP
public import DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP
public import DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality
public import DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring

@[expose] public section

/-!
Zero-premise instantiations of all four downstream K2 online-soundness interfaces
from `Oracles.FastFaceSoundness`, `Oracles.FastBoundarySoundness`, and `Oracles.FastOnlineSoundness`:

1. `voronoiK2OnlineUbSound: Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound`
2. `voronoiK2SectorSound: Bridges.NativeSectorDP.VoronoiK2SectorSound`
3. `voronoiK2FastSound: Bridges.NativeFlowDuality.VoronoiK2FastSound`
4. `d1FastK2Sound (tolFace tolBnd: Int): CyclicDP.RingAndTreeWiring.D1FastK2Sound`

All field conversions between the mirrored spec/interval wrappers are definitionally
equal and discharged directly without additional axioms, `sorry`, or `native_decide`.
-/

namespace DiskCovering.N30.Lower.Residual.Oracles.FastInstances

/-- Zero-premise `VoronoiK2OnlineUbSound` for `Bridges.NativeCyclicDP` (and `CyclicDP.TreeWiring`,
`OneDeep.OnlineVerifier`, `CyclicDP.RingAndTreeWiring`). -/
public theorem voronoiK2OnlineUbSound : DiskCovering.N30.Lower.Residual.Bridges.NativeCyclicDP.VoronoiK2OnlineUbSound where
  face_sound sp tolRaw v fb h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness.evalFaceUpperOnline_sound sp tolRaw v fb h
  bnd_sound sp tolRaw v fb hU h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness.evalBoundaryUpperOnline_sound sp tolRaw v fb hU h

/-- Zero-premise `VoronoiK2SectorSound` for `Bridges.NativeSectorDP`. -/
public theorem voronoiK2SectorSound : DiskCovering.N30.Lower.Residual.Bridges.NativeSectorDP.VoronoiK2SectorSound where
  face_sound sp tolRaw v fb h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness.evalFaceUpperOnline_sound sp tolRaw v fb h
  bnd_sound sp tolRaw v fb hU h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness.evalBoundaryUpperOnline_sound sp tolRaw v fb hU h
  eq8_sound := DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness.native_checkEq8_sound

/-- Zero-premise `VoronoiK2FastSound` for `Bridges.NativeFlowDuality`. -/
public theorem voronoiK2FastSound : DiskCovering.N30.Lower.Residual.Bridges.NativeFlowDuality.VoronoiK2FastSound where
  face_budget_sound sp _ _ _ h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastFaceSoundness.native_autoCheckFaceBudget_sound sp h
  bnd_budget_sound sp b maxDepth maxBoxes hU h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastBoundarySoundness.native_autoCheckBoundaryBudget_sound sp b maxDepth maxBoxes hU h
  pad_budget_sound sp _ _ _ h :=
    DiskCovering.N30.Lower.Residual.Oracles.FastOnlineSoundness.native_autoCheckPadBudget_sound sp h

/-- Zero-premise `D1FastK2Sound` constructor parameterized by tolerances `(tolFace, tolBnd)`
for `CyclicDP.RingAndTreeWiring`. -/
public def d1FastK2Sound (tolFace tolBnd : Int) : DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.D1FastK2Sound :=
  DiskCovering.N30.Lower.Residual.CyclicDP.RingAndTreeWiring.D1FastK2Sound.ofVoronoiK2Online voronoiK2OnlineUbSound tolFace tolBnd

end DiskCovering.N30.Lower.Residual.Oracles.FastInstances
