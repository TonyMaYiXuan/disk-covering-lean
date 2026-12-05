module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block090

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨377,
    "1c 1 7 0 s 0 e m 3b @8,3 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1f @8,7 1g @8,7 1w @8,6 1 b 0 d l @8,4 e @8,7 f @8,7 i @8,7 \
      k @8,7 l @8,7 m @8,7 n @8,7 r @8,7 s @8,7 t @8,7 u @8,7 v @8,7 z @8,7 10 @8,7 11 @8,7 12 @8,7 17 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g @8,7 1h \
      @8,7 1i @8,7 1n @8,7 1o @8,7 1r @8,7 1v @8,7 1w @8,7 23 @8,7 2b @8,4 2 7 8 0 m 3c 2 7 g @6,5 o @6,5 w @6,3"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block090
