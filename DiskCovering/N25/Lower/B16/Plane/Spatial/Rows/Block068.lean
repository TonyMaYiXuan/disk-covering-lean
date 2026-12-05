module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block068

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block036.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block036.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨412,
    "1c 1 6 1 s 0 b l 3c @8,3 t @8,7 10 @8,7 11 @8,7 18 @8,7 19 @8,4 8 c 0 1 1u 1v 3c 0 s c 2 6 o 0 m 3d 2 6 w @6,5 14 @6,3 8 d 1 1 1w 1x 3d 0 t d 8 d \
      2 @a,9 3 @a,7 1 7 0 e 0 e n 3e @8,3 l @8,7 m @8,7 n @8,7 t @8,7 u @8,6 1 t 0 d m @8,4 10 @8,7 11 @8,7 18 @8,7 19 @8,4 8 e 4 1 1y 1z 3e 0 u e 8 e \
      5 @a,7 2 7 8 0 n 3f 2 7 g @6,5 o @6,3 8 f 6 1 20 21 3f 0 v f 8 f 7 @a,9 8 @a,7 5 0 8 sr5nn tro8w yo5v 3pyj4 3g 16 17 22 23 3 3 0 1 0 8 3g 3h 5 2 \
      8 @i,2 @m,2 3i 1e 1f @k,6 2 8 3i 3j 5 3 8 -l1scr @i,1 l1scr @2,1 3k 1i 1j 22 23 5 4 8 -1njchr 1njchs 0 3m 1m 1n @v,3 4 0 4 4 8 3m 3n 5 5 @v,3 \
      @2,2 3o 1q 1r @v,3 6 8 0 @w,2 3q 1u 1v @v,5 6 6 8 3q 3r 5 7 8 @1o,2 @v,2 3s 1y 1z 22 23 a 0 2 8 r 3j 3h a 3 4 8 z 3n 3l a 4 5 8 11 3p 3n a 5 6 8 \
      13 3r 3p a 6 7 8 15 3t 3r"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block068
