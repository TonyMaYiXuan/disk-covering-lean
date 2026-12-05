module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block036

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨511,
    "q 6 0 7 6 8 1njchr 1njchs 0 3 5 4 5 3q 1u 1v 22 23 2i 2j @j,8 8 h f h @j,a 7 8 -l1scr tro8w @2,2 7 p o p 3s 1y 1z @k,9 -ms81j @13,1 -1j0701 @2,1 \
      @14,4 @k,8 1 0 0 1 @1n,3 @13,4 o 16 17 1a 1b 18 19 6 1 1 1 2 0 @k,2 @j,4 u 1a 1b 1e 1f 1c 1d 6 1 2 2 3 @j,3 l t k t w 1e 1f 1i 1j 1g 1h @j,8 \
      @3r,4 @j,f @2n,4 @j,c @37,2 1j0701 @13,h @k,4 @14,d 3 3 4 @49,2 ms81j @2q,5 y 1i 1j 1m 1n 1k 1l @k,9 @14,4 @k,9 4 4 5 @k,2 @1q,2 @14,4 10 1m 1n \
      1q 1r 1o 1p @k,9 @2s,4 @k,g @1o,4 @k,9 5 5 6 @73,4 @1o,4 12 1q 1r 1u 1v 1s 1t @k,9 @1o,4 @k,g @1o,4 @k,9 6 6 7 @3u,2 @1o,6 14 1u 1v 1y 1z 1w 1x \
      @k,9 @14,4 @k,9 7 7 @76,3 0 @13,4 s 1y 1z 16 17 20 21 @j,8 @2q,4 @j,f @1l,4 @j,c @7n,2 @5h,6 @k,g @14,b"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block036
