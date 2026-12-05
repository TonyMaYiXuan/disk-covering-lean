module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block017

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨23,
    "3 3 4 1 7 7 9 7u 7v a 0 7 9 u 7v 7r a 0 1 9 o 7t 7r"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block001.before Frame.Block001.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 284))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block001.cols Frame.Block001.before Frame.Block001.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.pays (coordinates H Frame.Block001.cols) data := by
  exact Cert.soundWithManual H Frame.Block001.cols Frame.Block001.before Frame.Block001.other
    sectors itemsPayload manualRows prior (Frame.Block001.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block017
