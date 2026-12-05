module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block053

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨525,
    "1c 4 1 1 1 -sr5nn tro8w yo5v 3pyj4 1a 1b 1c 1d @c,3 2 l1scr @c,1 @2,2 1e 1f @c,6 tro8v 1njchs 2kt5b 2z60w @c,6 2 2 -l1scr @o,5 1g 1h @c,4 -2kt5b \
      @m,1 @q,2 @c,7 3 @1c,4 1i 1j @c,6 @1c,4 @c,6 3 3 @2c,2 -yo5v 3pyj4 1i 1j 1k 1l @c,3 4 @a,2 sr5nn @e,1 1m 1n @c,4 4 4 -tro8v @10,1 @1q,2 1m 1n 1o \
      1p @c,4 @o,2 @12,2 @c,7 5 @2c,4 1q 1r @c,4 5 5 @a,2 @e,2 1q 1r 1s 1t @c,3 6 @20,4 1u 1v @c,6 @m,2 @1q,2 @c,6 6 6 @2a,2 @o,4 1w 1x @c,3 7 @20,4 \
      1y 1z @c,4 7 7 @3m,2 @1q,2 1y 1z 20 21 @c,4 @4c,4 @c,7 0 @2c,4 16 17 @c,6 @m,2 @5q,2 @c,4 5 0 1 @1n,4 o 16 17 1a 1b @c,3 0 -1njchr @10,1 @b,8 \
      @7k,2 @n,9 @7m,3 @1a,2 q 16 17 1e 1f 5 0 7 0 1njchr @z,1 s 16 17 1y 1z 5 1 2 @a,2 0 u 1a 1b @m,3 1 2 @3w,2 @1c,2 @c,a @2b,2 @c,6 2 3 @z,3 w 1e \
      1f 1i 1j 5 3 4 @7v,4 y 1i 1j 1m 1n @c,3 @19,2 @11,2 @c,6 4 5 @7v,4 10 1m 1n 1q 1r 5 @6j,4 @q,2 12 1q 1r 1u 1v 5 6 7 @6v,4 14 1u 1v @2y,3 6 7 \
      @6v,4 @c,5 1 0 0 y 0 0 g 30 @8,3 15 @8,7 16 @8,7 1d @8,7 1e @8,7 1l @8,7 1m @8,7 1t @8,7 20 @8,7 21 @8,7 22 @8,7 28 @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block053
