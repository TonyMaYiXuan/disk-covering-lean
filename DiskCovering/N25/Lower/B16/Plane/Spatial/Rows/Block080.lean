module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block080

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨571,
    "1c 4 1 3 4 0 1njchr 1njchs 1l 1m 1j 1k @b,4 -yo5v 3pyj4 sr5nn tro8w @c,8 -tro8v @m,1 2kt5b 2z60w @c,6 4 @c,3 -2kt5b @c,3 1n 1o @c,4 @10,2 -sr5nn \
      @10,3 @c,6 0 -1njchr @1n,3 @b,5 5 -l1scr @l,1 l1scr @2,1 1p 1q @c,6 @19,2 tro8v @o,1 @c,8 @19,2 yo5v 3pyj4 @c,6 5 5 @a,2 @e,2 1p 1q 1r 1s @c,4 \
      @y,2 @12,2 @c,8 @1m,2 @1q,2 @c,7 6 @y,2 @2p,2 1t 1u @c,6 @y,2 @3d,2 @c,8 @y,2 @2,2 @c,6 6 6 @49,2 @o,4 1v 1w @c,4 @4x,2 @1c,4 @c,6 @5l,2 0 @b,7 \
      7 @4y,4 1x 1y @c,6 @4y,4 @c,6 7 7 @1n,2 @3d,2 1x 1y 1z 20 @c,4 @3b,2 @2,2 @c,8 @m,2 @q,2 @c,7 0 @4b,4 15 16 @c,6 @4b,4 @c,8 @3b,4 @c,4 5 0 1 \
      @2n,4 n 15 16 19 1a @c,3 @5y,4 @c,7 2 @1n,4 p 15 16 1d 1e @c,3 @1n,4 @c,7 7 @10,2 @4o,2 r 15 16 1x 1y @c,3 @a8,3 @b,6 1 2 @4x,3 t 19 1a @y,3 1 2 \
      @2l,4 @c,8 @5w,4 @c,6 2 3 @z,3 v 1d 1e 1h 1i @b,3 @n,2 @1z,2 @c,6 3 4 @58,4 x 1h 1i 1l 1m @c,3 @58,4 @c,8 @2x,4 @c,6 4 5 @cu,4 z 1l 1m 1p 1q \
      @c,3 @cu,4 @c,6 @9j,4 @1e,2 11 1p 1q 1t 1u @c,3 @bj,4 @c,6 6 7 @aj,4 13 1t 1u @4a,3 6 7 @aj,4 @c,8 @aj,4 @c,5 4 1 0 9 @dk,4 2v 2w 17 18"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block080
