module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block118

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨472,
    "o 6 1 1 1 2 0 1njchr 1njchs 7 p o p t 19 1a 1d 1e 1b 1c 6 1 2 2 3 @j,3 l t k t v 1d 1e 1h 1i 1f 1g @j,8 3 5 4 5 @j,f 8 h f h @j,c -ms81j @i,1 \
      1j0701 @13,h @k,4 @14,d 3 3 4 -1j0701 @i,1 ms81j @2q,5 x 1h 1i 1l 1m 1j 1k @k,9 @1o,4 @k,g @1o,4 @k,9 4 4 5 @k,2 @2a,2 @1o,4 z 1l 1m 1p 1q 1n 1o \
      @k,9 @1o,4 @k,g @1o,4 @k,9 5 5 6 @i,2 @m,2 @1o,4 11 1p 1q 1t 1u 1r 1s @k,9 @1o,4 @k,g @1o,4 @k,9 6 6 7 @3u,2 @1o,6 13 1t 1u 1x 1y 1v 1w @k,9 \
      @14,4 @k,9 7 7 @7q,3 0 @13,4 r 1x 1y 15 16 1z 20 @j,8 @2q,4 @j,a 0 9 @3a,8 7o 15 16 2v 2w @k,b @26,4 @k,c 0 -1njchr @13,h @j,3 @12,j @ck,4 @j,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block118
