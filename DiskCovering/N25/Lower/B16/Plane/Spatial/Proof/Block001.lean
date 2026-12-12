module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block001

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block001.lower
  upper := Frame.Block001.upper
  rows := Rows.Block015.data ++
    Rows.Block016.data ++
    Rows.Block017.data
  cuts := Frame.Block001.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check schedule2.final.stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen)

private theorem paid (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.pays (coordinates H Frame.Block001.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block015.data _ (Rows.Block015.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block016.data _ (Rows.Block016.sound H prior)
  exact Rows.Block017.sound H prior

theorem close (prior : Ready H Frame.Block001.before) : False :=
  Contraction.Replay.closing schedule2.final view actual_check _ (Frame.Block001.box H prior) (paid H prior)

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block001
