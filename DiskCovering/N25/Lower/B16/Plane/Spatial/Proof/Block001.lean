module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block015
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block016
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block017
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block015
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block016
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block017

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Proof.Block001

open Classification Classification.B16CandidateSource Contraction Entrance
open scoped BigOperators

def view : Replay.View where
  lower := Frame.Block001.lower
  upper := Frame.Block001.upper
  rows := Rows.Block015.data ++
    Rows.Block016.data ++
    Rows.Block017.data
  cuts := Frame.Block001.targets

theorem actual_check : (fun v : Replay.View => v.check schedule2.final.stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen)

private theorem paid (prior : Ready H Frame.Block001.before) :
    Replay.pays (coordinates H Frame.Block001.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Replay.pays_append Rows.Block015.data _ (Rows.Block015.sound H prior)
  apply Replay.pays_append Rows.Block016.data _ (Rows.Block016.sound H prior)
  exact Rows.Block017.sound H prior

theorem close (prior : Ready H Frame.Block001.before) : False :=
  Replay.closing schedule2.final view actual_check _ (Frame.Block001.box H prior) (paid H prior)

end DiskCovering.N25.B16.Plane.Spatial.Proof.Block001
