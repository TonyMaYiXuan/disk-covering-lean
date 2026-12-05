module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block051

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨631,
    "w 6 0 4 3 4 1j0701 1njchs -ms81j @2,1 l t k t y 1i 1j 1m 1n 2c 2d @k,9 3 5 4 5 @k,b 8 -l1scr tro8w @2,2 8 h f h 3k 1i 1j 22 23 @k,b 7 p o p @k,a \
      4 8 0 1njchr @1n,1 @13,4 3m 1m 1n @j,6 5 4 5 @27,2 ms81j @2r,5 10 1m 1n 1q 1r 2e 2f @k,9 @2r,4 @k,b 8 0 -1njchr @1n,a @j,5 5 @2q,3 l1scr @3a,5 \
      3o 1q 1r @k,6 6 5 6 @1l,2 @1p,2 @27,4 12 1q 1r 1u 1v 2g 2h @k,9 @27,4 @k,b 8 @1m,2 @4y,6 @1o,5 @k,5 6 8 @2q,2 0 @j,4 3q 1u 1v @j,6 7 6 7 @6j,2 \
      @27,6 14 1u 1v 1y 1z 2i 2j @k,9 @27,4 @k,b 8 @60,2 @1n,a @j,5 7 @7o,9 3s 1y 1z @k,d @7o,4 @k,8 1 0 0 1 @1n,7 o 16 17 1a 1b 18 19 6 1 1 1 2 @87,7 \
      u 1a 1b 1e 1f 1c 1d 6 1 2 2 3 @j,3 @3s,4 w 1e 1f 1i 1j 1g 1h @j,8 @3r,4 @j,9 3 3 4 -1j0701 @99,7 @bg,5 1k 1l @k,9 @c0,9 @k,4 4 4 5 @k,2 @d4,6 \
      @9t,5 1o 1p @k,9 @ad,9 @k,4 5 5 6 @i,2 @m,2 @9a,9 1s 1t @k,9 @9a,9 @k,4 6 6 7 @2q,2 @14,6 @7n,5 1w 1x @k,9 @87,9 @k,4 7 7 @4y,3 0 @13,4 s 1y 1z \
      16 17 20 21 @j,8 @12,4 @j,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block051
