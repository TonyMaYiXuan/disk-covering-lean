module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block020

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨575,
    "1c 4 0 2 0 -l1scr tro8w @2,2 16 17 28 29 @c,3 7 -tro8v 1njchs 2kt5b 2z60w 1y 1z @c,6 @m,2 l1scr @2,1 @c,7 8 @m,2 @q,2 22 23 @c,6 sr5nn @m,1 -yo5v \
      3pyj4 @c,6 3 2 @1o,4 1e 1f 2a 2b @c,3 3 @1a,2 @c,2 1i 1j @c,6 @1c,4 @c,7 8 @1a,2 @1e,2 22 23 @c,6 @2o,4 @c,6 4 3 0 -1njchr @z,3 2c 2d @b,4 yo5v \
      @z,1 -sr5nn @1n,3 @c,6 tro8v @m,1 -2kt5b @z,1 @c,7 4 @1l,2 @q,2 1m 1n @c,6 @1l,2 @q,2 @c,7 8 @4b,4 22 23 @c,6 @1a,2 @o,2 @c,6 5 4 @3n,4 1m 1n 2e \
      2f @c,4 @3n,4 @c,7 5 @y,2 @e,2 1q 1r @c,6 @2a,2 @2e,2 @c,7 8 @3a,2 @5n,4 @c,6 @20,2 @6b,4 @c,4 6 5 @3c,4 1q 1r 2g 2h @c,4 @3c,4 @c,7 6 @5b,4 1u \
      1v @c,6 @3o,4 @c,7 @5z,3 @1q,2 22 23 @c,6 @2a,2 @2e,2 @c,6 7 6 @3c,4 1u 1v 2i 2j @c,4 @3c,4 @c,7 7 @50,4 1y 1z @c,6 @1a,2 @q,2 @c,8 @7m,2 0 @b,7 \
      8 @7b,4 22 23 @c,6 @5z,4 @c,5 1 0 0 @3z,4 16 17 18 19 @c,3 1 @10,4 1a 1b @c,6 @10,4 @c,8 @bm,4 @c,6 1 1 @am,4 1a 1b 1c 1d @c,4 @4z,4 @c,8 @3n,4 \
      @c,7 2 @4n,4 1e 1f @c,4 2 2 @6b,4 1e 1f 1g 1h @c,4 @1c,4 @c,8 @1c,4 @c,7 @dm,3 @2,2 1i 1j 1g 1h"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block020
