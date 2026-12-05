module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block138
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block139
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block138
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block139

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Proof.Block010

open Classification Classification.B16CandidateSource Contraction Entrance
open scoped BigOperators

def view : Replay.View where
  lower := Frame.Block010.lower
  upper := Frame.Block010.upper
  rows := Rows.Block138.data ++
    Rows.Block139.data
  cuts := Frame.Block010.targets

theorem actual_check : (fun v : Replay.View => v.check schedule4.final.stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired)

private theorem paid (prior : Ready H Frame.Block010.before) :
    Replay.pays (coordinates H Frame.Block010.cols) view.rows := by
  simp only [view]
  apply Replay.pays_append Rows.Block138.data _ (Rows.Block138.sound H prior)
  exact Rows.Block139.sound H prior

theorem close (prior : Ready H Frame.Block010.before) : False :=
  Replay.closing schedule4.final view actual_check _ (Frame.Block010.box H prior) (paid H prior)

end DiskCovering.N25.B16.Plane.Spatial.Proof.Block010
