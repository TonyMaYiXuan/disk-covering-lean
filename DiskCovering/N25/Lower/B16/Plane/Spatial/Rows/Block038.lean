module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block038

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨572,
    "1c 4 0 7 6 yo5v 3pyj4 sr5nn tro8w 1u 1v 2i 2j @c,3 7 -2kt5b 2z60w tro8v 1njchs 1y 1z @c,6 -sr5nn @m,1 @q,2 @c,8 -1njchr @m,1 0 @b,7 8 @x,2 @11,2 \
      22 23 @c,6 l1scr @z,1 -l1scr @2,1 @c,5 1 0 0 2kt5b @1n,3 16 17 18 19 @c,3 1 @10,4 1a 1b @c,6 @10,4 @c,8 @2x,2 -yo5v 3pyj4 @c,6 1 1 @a,2 @e,2 1a \
      1b 1c 1d @c,4 @y,2 @12,2 @c,8 @3n,4 @c,7 2 @a,2 @2e,2 1e 1f @c,4 2 2 @10,4 1e 1f 1g 1h @c,4 @10,4 @c,7 3 @m,2 @2,2 1i 1j @c,6 @1c,4 @c,6 3 3 \
      @5b,2 @2q,2 1i 1j 1k 1l @c,4 @1c,2 -tro8v @q,1 @c,7 4 @3c,4 1m 1n @c,6 @m,2 @1c,2 @c,6 4 @c,3 @12,2 1m 1n 1o 1p @c,4 @10,2 @1q,2 @c,7 5 @30,4 1q \
      1r @c,4 5 5 @60,4 1q 1r 1s 1t @c,3 6 @2o,4 1u 1v @c,6 @2o,4 @c,6 6 6 @2a,2 @c,4 1w 1x @c,4 @6o,4 @c,7 7 @2o,4 1y 1z @c,6 @2o,4 @c,6 7 7 @8o,4 1y \
      1z 20 21 @c,4 @5o,4 @c,7 0 @30,4 16 17 @c,6 @90,4 @c,4 5 0 @8n,3 @1n,2 o 16 17 1a 1b @c,3 0 @bb,2 @b,8 @bv,2 @n,9 2 @1a,4 q 16 17 1e 1f 5 0 7 0 \
      1njchr @z,1 s 16 17 1y 1z 5 1 2 @a,2 0 u 1a 1b @m,3 1 2 @48,2 @1c,2 @c,a @2b,2 @c,6 2 3 @z,3 w 1e 1f 1i 1j 5 3 4 @97,4 y 1i 1j 1m 1n @c,3 @f6,4 \
      @c,6 4 5 @8v,4 10 1m 1n 1q 1r"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block038
