module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block087

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨381,
    "1c 1 5 0 1a 0 a k 37 @8,3 1b @8,7 1h @8,7 1i @8,7 1j @8,7 1o @8,7 1p @8,7 1w @8,7 1x @8,7 23 @8,7 24 @8,7 25 @8,7 2b @8,7 2c @8,6 1 f 0 9 j @8,4 \
      j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,7 18 @8,7 19 @8,7 1a @8,7 1b @8,7 1h @8,7 1i @8,7 \
      1j @8,7 1o @8,7 1p @8,7 1q @8,7 1w @8,7 1x @8,7 23 @8,7 24 @8,7 25 @8,7 2b @8,7 2c @8,7 2j @8,4 2 5 8 0 k 38 2 5 g @6,3"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block087
