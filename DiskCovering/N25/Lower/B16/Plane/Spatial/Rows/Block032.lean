module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block032

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨385,
    "1c 3 g 0 0 0 2 q r 3 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 p @8,7 a 0 2 0 7 s t 3 b @8,7 c @8,7 d @8,7 f @8,7 g 0 0 1 2 u v 3 a 0 3 2 3 w x 3 \
      b @8,7 c @8,7 d @8,7 f @8,7 a 0 4 3 4 y z 3 b @8,7 c @8,7 d @o,9 5 4 5 10 11 @o,3 @8,6 d @8,7 e @8,7 g @8,7 b 0 6 5 6 12 13 3 c @8,7 d @8,7 e \
      @8,7 g @8,7 a 0 7 6 7 14 15 3 b @8,7 c @8,7 d @o,9 1 0 8 3g 3h @o,3 @8,6 d @8,7 e @8,7 f @8,7 g @8,7 b 0 1 2 8 3i 3j @1c,4 @8,5 d @8,7 e @8,7 f \
      @8,6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block032
