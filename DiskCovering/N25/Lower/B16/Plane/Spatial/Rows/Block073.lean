module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block073

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨275,
    "e 6 1 0 0 1 1njchr 1njchs 0 3 5 4 5 o 16 17 1a 1b 18 19 6 1 1 1 2 0 @k,2 @j,4 u 1a 1b 1e 1f 1c 1d 6 1 2 2 3 @j,3 l t k t w 1e 1f 1i 1j 1g 1h @j,8 \
      @12,4 @j,9 3 3 4 -1j0701 @i,1 ms81j @13,5 y 1i 1j 1m 1n 1k 1l @k,9 @14,4 @k,9 4 4 5 @k,2 -ms81j @14,5 10 1m 1n 1q 1r 1o 1p @k,9 @14,4 @k,9 5 5 6 \
      @i,2 @m,2 @14,4 12 1q 1r 1u 1v 1s 1t @k,9 @14,4 @k,9 6 6 7 @2q,2 @14,6 14 1u 1v 1y 1z 1w 1x @k,9 @14,4 @k,9 7 7 @4y,3 0 @13,4 s 1y 1z 16 17 20 \
      21 @j,8 @12,4 @j,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block073
