module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block059

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block028.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block028.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨424,
    "1c 8 f 1 1 20 21 3f 0 v f 8 f 2 @a,7 5 0 8 1njchr 1njchs 0 3g 16 17 22 23 @b,3 sr5nn tro8w yo5v 3pyj4 @c,5 3 3 0 1 0 8 3g 3h 5 2 8 @i,2 @m,2 3i \
      1e 1f @w,3 2 8 0 @18,2 @b,5 @v,4 2 8 3i 3j 5 3 8 -tro8v @i,1 2kt5b 2z60w 3k 1i 1j @v,3 3 8 -l1scr tro8w l1scr @2,1 @c,5 3 4 0 3 3 8 3k 3l 5 4 8 \
      -1njchr @2m,2 3m 1m 1n @j,5 4 4 8 3m 3n 5 5 @13,3 @2,2 3o 1q 1r @1f,3 6 8 0 @w,2 3q 1u 1v @v,5 6 6 8 3q 3r 5 7 8 @1w,2 @v,2 3s 1y 1z @v,3 7 8 \
      @2k,2 @2o,2 @c,5 @w,3 2 7 8 3s 3t a 0 2 8 r 3j 3h a 3 4 8 z 3n 3l a 4 5 8 11 3p 3n a 5 6 8 13 3r 3p a 6 7 8 15 3t 3r 3 b 0 0 0 1 o p 3 c @8,7 e \
      @8,7 g @8,7 h @8,3 2 q r 3 i @8,7 j @8,7 k @8,7 m @8,7 b 0 0 1 2 u v @20,4 @8,5 e @8,7 g @8,7 b 0 4 3 4 y z @w,3 @8,6 b 0 5 4 5 10 11 @g,3 @8,6 \
      d @8,7 b 0 6 5 6 12 13 @o,3 @8,6 d @8,7 b 0 7 6 7 14 15 @o,3 @8,8 @ac,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block059
