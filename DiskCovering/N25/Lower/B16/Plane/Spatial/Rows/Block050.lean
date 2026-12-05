module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block022
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block023
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block022
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block023
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block050

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block017.entry ++
  (List.finRange 12).map Scalars.Block022.entry ++
  (List.finRange 12).map Scalars.Block023.entry ++
  (List.finRange 12).map Scalars.Block024.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block017.checked j
  · rw [← hj]; exact Scalars.Block022.checked j
  · rw [← hj]; exact Scalars.Block023.checked j
  · rw [← hj]; exact Scalars.Block024.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨449,
    "1c 9 b 3 3b 4y 4z r b 9 b 2 @8,5 7 b 7 1s 1t 3b 4z @8,3 8 @8,7 9 @8,7 f @8,7 a @8,7 g @8,7 h @8,5 b c 1 50 9 c 2 3c 50 51 s c 7 c i 1u 1v 3c 51 \
      @8,3 j @8,7 k @8,7 l @8,7 m @8,7 n @8,5 b d 1 52 9 d 2 3d 52 53 t d 7 d o 1w 1x 3d 53 @8,3 p @8,7 q @8,7 r @8,7 s @8,7 t @8,5 b e 1 54 9 e 2 3e \
      54 55 u e 7 e u 1y 1z 3e 55 @8,3 v @8,7 w @8,7 x @8,7 y @8,7 z @8,5 b f 1 56 9 f 3 3f 56 57 v f 9 f 2 @8,5 7 f 10 20 21 3f 57 @8,3 11 @8,7 12 \
      @8,7 13 @8,7 14 @8,5 6 0 0 0 1 -1njchr 1njchs 0 8 h f h o 16 17 1a 1b 24 25 @j,4 2 l1scr tro8w @2,2 @k,4 q 16 17 1e 1f @k,5 1 2 0 @14,2 @j,4 u \
      1a 1b @j,6 1 0 2 -l1scr tro8w @2,2 @13,9 26 27 @k,9 7 p o p @k,b 8 0 1njchr @1n,1 3 5 4 5 3g 16 17 22 23 @j,5 2 8 @i,2 0 @j,4 3i 1e 1f @j,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block050
