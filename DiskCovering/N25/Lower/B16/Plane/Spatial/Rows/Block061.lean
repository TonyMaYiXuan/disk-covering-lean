module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block025
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block029
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block030
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block025
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block029
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block030

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block061

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block024.entry ++
  (List.finRange 12).map Scalars.Block025.entry ++
  (List.finRange 12).map Scalars.Block028.entry ++
  (List.finRange 12).map Scalars.Block029.entry ++
  (List.finRange 12).map Scalars.Block030.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block024.checked j
  · rw [← hj]; exact Scalars.Block025.checked j
  · rw [← hj]; exact Scalars.Block028.checked j
  · rw [← hj]; exact Scalars.Block029.checked j
  · rw [← hj]; exact Scalars.Block030.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨357,
    "1c 7 1 w 18 19 31 4f 1 7 1 x @8,7 y @8,7 z @8,6 2 10 1a 1b 32 4h 2 7 2 11 @8,7 12 @8,7 13 @8,5 b 3 0 4i 9 3 0 33 4i 4j j 3 9 3 1 @8,5 7 3 14 1c \
      1d 33 4j @8,3 9 @8,7 15 @8,7 16 @8,7 17 @8,6 4 18 1e 1f 34 4l 4 7 4 19 @8,7 1a @8,5 b 5 0 4m b 5 1 4m 9 5 1 35 4m 4n l 5 9 5 2 @8,5 7 5 d 1g 1h \
      35 4n @8,3 1b @8,7 f @8,7 g @8,7 1c @8,5 b 6 0 4o 9 6 1 36 4o 4p m 6 7 6 i 1i 1j 36 4p @8,3 1d @8,7 1e @8,7 1f @8,7 1g @8,5 b 7 1 4q 9 7 2 37 4q \
      4r n 7 7 7 1h 1k 1l 37 4r @8,3 l @8,7 m @8,7 1i @8,5 b 8 0 4s b 8 1 4s 9 8 0 38 4s 4t o 8 9 8 1 @8,7 2 @8,5 7 8 1j 1m 1n 38 4t @8,3 n @8,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block061
