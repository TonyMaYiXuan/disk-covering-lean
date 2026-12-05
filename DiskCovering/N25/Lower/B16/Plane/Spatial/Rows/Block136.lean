module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block136

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨945,
    "1c 6 0 0 1 2 0 -1njchr 1njchs 7 p o p t 19 1a 1d 1e 23 24 6 0 1 0 2 -l1scr tro8w @2,2 8 h f h p 15 16 1d 1e 25 26 @k,9 @14,4 @k,g j 51 50 51 @k,b \
      8 0 1njchr @27,1 l t k t 3d 15 16 21 22 @j,a 3 5 4 5 @j,c -ms81j @i,1 1j0701 @k,f 2 8 @i,2 @m,2 @k,4 3f 1d 1e @k,d @3u,4 @k,9 3 2 3 @4x,3 @13,4 \
      v 1d 1e 1h 1i 29 2a @j,4 8 -1j0701 @i,1 ms81j @13,a @k,5 3 8 l1scr tro8w @2,2 @4x,4 3h 1h 1i @k,6 4 3 4 @27,4 @4e,4 x 1h 1i 1l 1m 2b 2c @k,9 \
      @28,4 @k,b 8 @6l,8 @1o,5 @k,5 4 @5i,8 3j 1l 1m @j,c @3a,4 @j,9 @v,3 @26,2 @3u,2 @13,4 z 1l 1m 1p 1q 2d 2e @k,9 @14,4 @k,b 8 @5h,3 @1n,9 @j,5 5 \
      @39,3 @4x,2 @k,4 3l 1p 1q @k,6 6 5 6 @1l,2 @1p,2 @4x,4 11 1p 1q 1t 1u 2f 2g @k,9 @2r,4 @k,g @1o,4 @k,b @75,3 @cm,6 @28,5 @k,5 6 8 @3a,2 0 @j,4 \
      3n 1t 1u @j,6 7 6 7 @az,4 @2r,4 13 1t 1u 1x 1y 2h 2i @k,9 @2r,4 @k,b 8 @6k,2 @1n,a @j,5 7 @87,9 3p 1x 1y @k,5 1 0 0 9 @4e,8 7o 15 16 2v 2w 17 18 \
      @k,9 @1o,4 @k,c @9b,7 @j,f @12,j @2p,4 @j,c @4c,4 @13,e 1 @2p,5 @i1,4 7q 19 1a @k,9 @4d,8 @k,g @14,d 1 1 2 @4x,8 @ld,5 1b 1c @k,5 @3u,7 @j,f \
      @mf,9 @j,4 2 2 3 @kr,7 @i1,5 1f 1g @j,8 @ik,9 @j,7 @98,8 @k,9 3 3 4 @j4,4 @i0,9 1j 1k @k,9 @i0,9 @k,4 4 4 5 @k,2 @j4,6 @fu,5 1n 1o"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block136
