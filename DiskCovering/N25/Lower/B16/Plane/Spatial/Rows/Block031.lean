module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block031

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨419,
    "1c 1 7 1 24 0 d m 3e @8,3 2b @8,4 2 7 8 0 n 3f 2 7 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,3 8 f 1 1 20 21 3f 0 -1 f 8 f 2 @a,9 3 @a,7 5 0 8 1njchr \
      1njchs 0 3g 16 17 22 23 @b,3 sr5nn tro8w yo5v 3pyj4 @c,5 3 2 0 1 0 8 3g 3h 3 3 @8,7 4 @8,6 5 2 8 @y,2 @12,2 3i 1e 1f @1c,3 2 8 0 @1o,2 @b,5 \
      @1b,4 2 8 3i 3j @1b,4 @8,5 4 @8,6 5 3 8 -tro8v @y,1 2kt5b 2z60w 3k 1i 1j @1b,3 3 8 -l1scr tro8w l1scr @2,1 @c,5 @w,3 3 3 8 3k 3l 3 5 @8,6 5 4 8 \
      -sr5nn @3f,3 3m 1m 1n @14,3 4 8 -1njchr @42,2 @b,5 3 4 0 4 4 8 3m 3n 5 5 @1n,3 @2,2 3o 1q 1r @k,5 @f,3 3o 3p 5 6 8 0 @14,2 3q 1u 1v @1e,3 6 \
      @45,3 @1s,2 @c,5 @v,3 6 6 8 3q 3r 5 7 8 @30,2 @1f,2 3s 1y 1z @w,3 7 8 @3o,2 @3s,2 @c,5 @w,3 2 7 8 3s 3t 3 5 @8,6 a 0 1 2 p v r a 0 2 8 r 3j 3h a \
      0 7 8 t 3t 3h a 2 3 8 x 3l 3j a 3 4 8 z 3n 3l a 4 5 8 11 3p 3n a 5 6 8 13 3r 3p a 6 7 8 15 3t 3r 3 g 0 0 0 1 o p 3 e @8,3 2 q r 3 f @8,6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block031
