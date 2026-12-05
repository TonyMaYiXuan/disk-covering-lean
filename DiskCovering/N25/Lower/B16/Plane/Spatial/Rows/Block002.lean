module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block002

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨573,
    "1c 4 0 6 8 -2kt5b 2z60w -tro8v 1njchs 23 24 2h 2i 4 0 7 5 2kt5b @c,1 tro8v @c,1 1r 1s 2j 2k @c,3 6 -l1scr tro8w l1scr @2,1 1v 1w @c,6 @10,2 @o,2 \
      @c,7 8 @1a,2 @e,2 23 24 @c,6 -yo5v 3pyj4 -sr5nn tro8w @c,5 1 0 0 sr5nn @a,1 yo5v @e,1 17 18 19 1a @c,4 @20,4 @c,7 1 @a,2 @1c,2 1b 1c @c,6 @2a,2 \
      @2e,2 @c,6 1 1 0 1njchr @p,1 1b 1c 1d 1e @b,4 @1z,2 @1p,2 @c,8 @2n,2 @1p,2 @c,8 @3n,4 @c,8 @3n,4 @c,7 2 @2n,4 1f 1g @c,6 @y,2 @2,2 @c,6 2 2 \
      @1c,4 1f 1g 1h 1i @c,4 @1c,4 @c,8 @4l,2 @4b,2 @c,7 3 @1o,4 1j 1k @c,6 @1o,4 @c,8 @m,2 @q,2 @c,6 3 3 @1c,2 @42,2 1j 1k 1l 1m @c,4 @7z,4 @c,7 4 \
      @4z,3 1n 1o @b,6 @4z,4 @c,8 @4z,4 @c,6 4 @c,3 @1d,2 1n 1o 1p 1q @c,4 @7y,4 @c,8 0 -1njchr @1n,3 @b,5 5 @4a,4 1r 1s @c,6 @4a,4 @c,6 5 5 @89,4 1r \
      1s 1t 1u @c,4 @89,4 @c,8 @2l,2 @2d,2 @c,7 6 @4a,4 1v 1w @c,6 @4a,4 @c,8 @1a,2 @2,2 @c,6 6 6 @1c,4 1v 1w 1x 1y @c,3 7 @10,4 1z 20 @c,6 @4b,4 @c,8 \
      @4b,4 @c,8 @4b,3 @b,6 7 7 @7l,4 1z 20 21 22 @c,4 @7l,4 @c,7 @cw,3 @1p,2 17 18 @c,6 @6w,2 @1p,2 @c,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block002
