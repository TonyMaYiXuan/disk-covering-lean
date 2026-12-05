module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block011

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨385,
    "1c 3 j 0 0 0 2 p q 3 k @8,7 l @8,7 m @8,7 n @8,7 o @8,7 h 0 2 0 6 r s 3 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 o @8,7 9 @8,3 7 t u 3 a @8,7 d \
      @8,7 f @8,7 b 0 0 1 2 v w 3 e @8,7 o @8,7 b 0 4 2 3 x y @o,3 @8,6 j @8,7 b 0 5 3 4 z 10 3 c @8,7 d @8,7 e @8,7 k @8,7 b 0 6 4 5 11 12 3 c @8,7 d \
      @8,7 e @8,7 k @8,7 b 0 7 5 6 13 14 @o,3 @8,6 j @8,7 b 0 2 6 7 15 16 @o,3 @8,6 o @8,7 a 0 1 0 8 3f 3g @w,3 @8,6 c @8,a 2 8 3h 3i 3 d @8,7 e @8,7 \
      f @8,7 g @8,6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block011
