module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block120

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨573,
    "1c 4 0 5 5 yo5v 3pyj4 sr5nn tro8w 1p 1q 2d 2e @c,3 8 -sr5nn @a,1 -yo5v @e,1 21 22 @c,6 -2kt5b 2z60w -tro8v 1njchs @c,6 6 5 @y,2 @12,2 1p 1q 2f 2g \
      @c,4 2kt5b @o,1 tro8v @o,1 @c,7 6 @y,2 @e,2 1t 1u @c,6 -l1scr tro8w l1scr @2,1 @c,7 8 @o,2 @1q,2 21 22 @c,6 @2a,2 @2e,2 @c,6 7 6 @1m,2 @1c,4 2h \
      2i @c,4 @3c,4 @c,7 7 @1a,2 @q,2 1x 1y @c,6 @1a,2 @q,2 @c,8 -1njchr @m,1 0 @b,7 8 @x,2 @2b,4 @c,6 @2x,2 @31,2 @c,5 1 0 0 @4b,4 15 16 17 18 @c,3 1 \
      0 @1c,2 19 1a @b,6 @l,2 @20,2 @c,8 @1n,4 @c,8 @1n,4 @c,8 @3w,2 @4o,2 @c,6 1 1 @4m,2 @21,2 19 1a 1b 1c @c,4 @5y,4 @c,8 @5y,4 @c,7 2 @6y,4 1d 1e \
      @c,6 @m,2 @2,2 @c,6 2 2 @10,4 1d 1e 1f 1g @c,4 @5m,4 @c,7 3 @10,4 1h 1i @c,6 @6y,4 @c,6 3 3 @9y,4 1h 1i 1j 1k @c,4 @9y,4 @c,7 4 0 1njchr @b,1 1l \
      1m @b,6 @3z,4 @c,8 @3z,4 @c,6 4 @c,3 @1d,2 1l 1m 1n 1o @c,4 @9l,4 @c,7 5 @3n,4 1p 1q @c,6 @3n,4 @c,6 5 5 @6z,4 1p 1q 1r 1s @c,4 @6z,4 @c,7 6 \
      @3n,4 1t 1u @c,6 @3n,4 @c,6 6 6 @7n,4 1t 1u 1v 1w @c,4 @3m,2 @10,4 @c,6 @4a,2 0 @b,7 7 @3n,4 1x 1y 1v 1w"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block120
