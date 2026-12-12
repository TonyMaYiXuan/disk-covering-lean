module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block006

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block006.lower
  upper := Frame.Block006.upper
  rows := Rows.Block074.data ++
    Rows.Block075.data
  cuts := Frame.Block006.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check schedule3.final.stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct)

private theorem paid (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.pays (coordinates H Frame.Block006.cols) view.rows := by
  simp only [view]
  apply Contraction.Replay.pays_append Rows.Block074.data _ (Rows.Block074.sound H prior)
  exact Rows.Block075.sound H prior

theorem close (prior : Ready H Frame.Block006.before) : False :=
  Contraction.Replay.closing schedule3.final view actual_check _ (Frame.Block006.box H prior) (paid H prior)

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block006
