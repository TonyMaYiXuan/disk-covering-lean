module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block040
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block041
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block040
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block041

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block072

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block036.entry ++
  (List.finRange 12).map Scalars.Block040.entry ++
  (List.finRange 12).map Scalars.Block041.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block036.checked j
  · rw [← hj]; exact Scalars.Block040.checked j
  · rw [← hj]; exact Scalars.Block041.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨485,
    "1c b c 0 50 b c 1 50 9 c 1 3c 50 51 s c 9 c 3 @8,7 2 @8,5 7 c k 1u 1v 3c 51 @8,3 l @8,7 m @8,5 b d 0 52 9 d 0 3d 52 53 t d 9 d 1 @8,5 7 d 1 1w 1x \
      3d 53 @8,3 n @8,7 2 @8,7 3 @8,7 o @8,5 b e 0 54 b e 1 54 9 e 1 3e 54 55 u e 9 e 3 @8,5 7 e p 1y 1z 3e 55 @8,3 4 @8,7 q @8,7 r @8,5 b f 0 56 b f \
      1 56 9 f 0 3f 56 57 v f 9 f 1 @8,7 3 @8,7 2 @8,5 7 f s 20 21 3f 57 @8,3 6 @8,7 t @8,7 u @8,7 v @8,7 w @8,7 x @8,5 6 0 1 0 2 -l1scr tro8w @2,2 7 \
      p o p q 16 17 1e 1f 26 27 6 0 4 3 4 1j0701 1njchs -ms81j @2,1 l t k t y 1i 1j 1m 1n 2c 2d @k,9 3 5 4 5 @k,a 4 8 0 1njchr @j,1 8 h f h 3m 1m 1n \
      22 23 @j,4 5 @j,3 -1njchr @j,a 2e 2f @j,3 5 8 @2o,2 l1scr @2,1 @k,4 3o 1q 1r @k,6 6 5 8 @i,2 @m,2 @k,9 2g 2h @k,3 6 8 @1m,2 0 @j,4 3q 1u 1v @j,6 \
      7 6 7 @37,2 @3b,2 @3t,4 14 1u 1v 1y 1z 2i 2j @k,9 @3t,4 @k,b 8 @3s,2 @1n,a 2i 2j"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block072
