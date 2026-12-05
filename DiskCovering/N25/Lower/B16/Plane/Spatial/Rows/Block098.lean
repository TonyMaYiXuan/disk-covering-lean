module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block098

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨944,
    "1c 6 0 7 6 7 -ms81j 1njchs 1j0701 @2,1 l t k t 13 1t 1u 1x 1y 2h 2i @k,9 3 5 4 5 @k,g 8 h f h @k,c -l1scr tro8w l1scr @2,1 @14,g @k,4 @14,f 8 \
      1njchr @1m,1 0 @13,4 3n 1t 1u 21 22 @j,a @12,4 @j,a 7 8 @1m,2 @2,2 7 p o p 3p 1x 1y @k,9 @3a,2 -1j0701 @3u,5 @k,g @1o,4 @k,8 1 0 0 1 @4c,2 @m,2 \
      @k,4 n 15 16 19 1a 17 18 @k,4 9 ms81j @5i,7 76 15 16 2v 2w @k,b @14,4 @k,g @3c,4 @k,c 0 @4g,2 @1n,g @j,3 @1m,g @j,3 @1l,e 1 9 @4b,2 @3t,2 @k,4 \
      78 19 1a @k,9 @61,4 j 51 50 51 @k,9 1 1 2 @4d,8 t 19 1a 1d 1e 1b 1c @k,5 @27,3 @ay,4 @j,f @26,4 @j,9 2 2 3 @12,7 v 1d 1e 1h 1i 1f 1g @j,8 @24,4 \
      @j,f @4u,4 @j,c @d2,8 @k,g @14,d 3 3 4 @5f,2 @4d,2 @2q,4 x 1h 1i 1l 1m 1j 1k @k,9 @14,4 @k,9 4 4 5 @6j,4 @14,4 z 1l 1m 1p 1q 1n 1o @k,9 @2s,4 \
      @k,g @1o,4 @k,9 5 5 6 @ck,4 @1o,4 11 1p 1q 1t 1u 1r 1s @k,9 @1o,4 @k,g @1o,4 @k,9 6 6 7 @3u,2 @1o,6 @gy,5 1v 1w @k,9 @hi,9 @k,7 @i0,2 @af,2 @k,d \
      7 7 @7q,3 0 f h 8 h r 1x 1y 15 16 1z 20 @j,8 @26,4 @j,f @3t,4 @j,f @24,4 @j,a 0 9 @4w,8 @e7,5 @k,b @fa,9 @k,b @fb,9 @k,7 0 -1njchr @1n,h @j,3 \
      @1m,g @j,3 @1l,b"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block098
