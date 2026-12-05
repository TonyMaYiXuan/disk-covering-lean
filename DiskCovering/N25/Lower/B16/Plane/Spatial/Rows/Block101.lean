module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block101

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨573,
    "1c 4 1 0 1 tro8v 1njchs -2kt5b 2z60w 19 1a 17 18 @c,4 l1scr tro8w -l1scr @2,1 @c,8 2kt5b @m,1 -tro8v @q,1 @c,8 sr5nn @m,1 -yo5v 3pyj4 @c,6 1 1 \
      @a,2 @e,2 19 1a 1b @1o,3 1 1 @y,2 @12,2 @c,8 @1m,2 @1q,2 @c,8 -sr5nn @a,1 yo5v @1c,3 @c,5 2 @y,2 @2q,2 1d 1e @c,6 @y,2 @2,2 @c,6 2 2 @1c,4 1d 1e \
      1f 1g @c,4 @3m,2 @10,4 @c,5 3 @10,4 1h 1i @c,6 @m,2 @1q,2 @c,6 3 3 @2c,2 @3e,2 1h 1i 1j 1k @c,4 @1c,2 @3e,2 @c,7 4 0 1njchr @b,1 1l 1m @b,6 \
      @4b,4 @c,8 @4b,4 @c,6 4 @c,3 @1d,2 1l 1m 1n 1o @c,4 @10,2 @21,2 @c,7 5 @3n,4 1p 1q @c,6 @3n,4 @c,8 @5b,4 @c,6 5 5 @a,2 @e,2 1p 1q 1r 1s @c,4 \
      @8b,4 @c,8 @8b,4 @c,7 6 @4b,4 1t 1u @c,6 @4b,4 @c,6 6 6 @8z,4 1t 1u 1v 1w @c,4 @8z,4 @c,8 @4y,2 0 @b,7 7 @4b,4 1x 1y @c,6 @4b,4 @c,6 7 7 @8m,4 \
      1x 1y 1z 20 @c,4 @7m,4 @c,8 @7m,4 @c,7 0 @3z,4 15 16 @c,6 @3z,4 @c,8 @3b,4 @c,4 5 0 @bl,3 @z,2 n 15 16 19 1a @c,3 @5m,4 @c,7 2 @1n,4 p 15 16 1d \
      1e @c,3 @1n,4 @c,7 7 @99,3 r 15 16 1x 1y 5 1 2 @4l,3 t 19 1a @m,3 @cj,4 @20,2 @c,8 @5k,4 @c,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block101
