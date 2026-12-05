module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block079

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨574,
    "1c 4 0 4 8 -l1scr tro8w l1scr @2,1 21 22 2b 2c @c,4 -2kt5b 2z60w tro8v 1njchs @c,8 -sr5nn @m,1 yo5v 3pyj4 @c,6 5 4 @y,2 @12,2 1l 1m 2d 2e @c,4 \
      2kt5b 2z60w -tro8v @10,1 @c,8 sr5nn @m,1 -yo5v 3pyj4 @c,7 5 @1m,2 @q,2 1p 1q @c,6 @1m,2 @q,2 @c,7 @20,3 @10,2 21 22 @c,6 @2o,2 @1o,2 @c,6 6 5 \
      @y,2 @12,2 1p 1q 2f 2g @c,4 @1m,2 @1q,2 @c,7 6 @y,2 @e,2 1t 1u @c,6 @4c,4 @c,7 8 @o,2 @1q,2 21 22 @c,6 @2a,2 @2e,2 @c,6 7 6 @3c,4 1t 1u 2h 2i \
      @c,4 @3c,4 @c,7 7 @5o,4 1x 1y @c,6 @5o,4 @c,8 -1njchr @m,1 0 @b,7 8 @x,2 @2b,4 @c,6 @6b,4 @c,5 1 0 0 @4b,4 15 16 17 18 @c,4 @4b,4 @c,8 @10,2 \
      @2,2 @c,7 1 0 @20,2 19 1a @b,6 @19,2 @2o,2 @c,8 @2b,4 @c,8 @2b,4 @c,8 @8m,4 @c,8 @8m,4 @c,6 1 1 0 1njchr @n,3 1b 1c @b,4 @l,2 @p,2 @c,8 @79,4 \
      @c,8 @79,4 @c,8 @5l,4 @c,7 2 @4m,4 1d 1e @c,6 @4m,4 @c,8 @4m,4 @c,6 2 2 @1o,4 1d 1e 1f 1g @c,4 @7l,4 @c,8 @20,4 @c,7 3 @1o,4 1h 1i @c,6 @1o,4 \
      @c,8 @9l,4 @c,6 3 3 @cl,4 1h 1i 1j 1k @c,4 @cl,4 @c,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block079
