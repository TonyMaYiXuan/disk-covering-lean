module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block021

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨559,
    "1c 4 1 2 3 tro8v 1njchs 2kt5b 2z60w 1i 1j 1g 1h 4 1 3 3 -sr5nn tro8w -yo5v 3pyj4 1i 1j 1k 1l @c,4 -2kt5b @m,1 -tro8v @q,1 @c,7 4 0 1njchr @b,1 1m \
      1n @b,6 @x,2 sr5nn tro8w @c,8 @x,2 @1n,2 @c,6 4 @c,3 @1d,2 1m 1n 1o 1p @c,4 @10,2 @21,2 @c,7 5 -l1scr @a,1 l1scr @2,1 1q 1r @c,6 @y,2 @31,2 @c,8 \
      @y,2 yo5v 3pyj4 @c,6 5 5 @a,2 @e,2 1q 1r 1s 1t @c,4 @y,2 @12,2 @c,8 @1m,2 @1q,2 @c,7 6 @4b,4 1u 1v @c,6 @4b,4 @c,6 6 6 @3m,2 @c,4 1w 1x @c,4 \
      @4a,2 @10,4 @c,6 @4y,2 0 @b,7 7 @4b,4 1y 1z @c,6 @4b,4 @c,6 7 7 @1n,2 @31,2 1y 1z 20 21 @c,4 @2z,2 @2,2 @c,7 0 @3n,4 16 17 @c,6 @3n,4 @c,8 @2z,4 \
      @c,4 5 0 1 @1z,4 o 16 17 1a 1b @c,3 0 -1njchr @m,1 @b,7 2 @1m,4 q 16 17 1e 1f @c,3 @1m,4 @c,8 @1m,4 @c,7 7 @6l,2 @4n,2 s 16 17 1y 1z @c,3 @9k,3 \
      @b,6 1 2 @4w,3 u 1a 1b @y,3 1 2 @w,2 @10,2 @c,6 2 3 @n,3 w 1e 1f 1i 1j @b,3 @n,4 @c,6 3 4 @c5,4 y 1i 1j 1m 1n @c,3 @29,4 @c,6 4 5 @bi,4 10 1m 1n \
      1q 1r @c,3 @bi,4 @c,6 @8i,4 @1e,2 12 1q 1r 1u 1v @c,3 @ai,4 @c,6 6 7 @9i,4 14 1u 1v @3m,3 6 7 @9i,4 @c,5 1 0 0 k 0 0 g 30 @8,3 p @8,7 s @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block021
