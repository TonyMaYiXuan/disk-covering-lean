module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block067
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block068
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block069
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block067
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block068
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block069

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block133

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block062.entry ++
  (List.finRange 12).map Scalars.Block063.entry ++
  (List.finRange 12).map Scalars.Block067.entry ++
  (List.finRange 12).map Scalars.Block068.entry ++
  (List.finRange 12).map Scalars.Block069.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block062.checked j
  · rw [← hj]; exact Scalars.Block063.checked j
  · rw [← hj]; exact Scalars.Block067.checked j
  · rw [← hj]; exact Scalars.Block068.checked j
  · rw [← hj]; exact Scalars.Block069.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨353,
    "1c 7 5 o 1f 1g 32 4k 5 7 5 p @8,7 3 @8,7 q @8,7 r @8,5 b 6 0 4l b 6 1 4l 9 6 1 33 4l 4m m 6 9 6 2 @8,5 7 6 s 1h 1i 33 4m @8,3 t @8,7 u @8,7 v \
      @8,7 w @8,7 x @8,5 b 7 0 4n b 7 1 4n 9 7 1 34 4n 4o n 7 9 7 2 @8,5 7 7 y 1j 1k 34 4o @8,3 7 @8,7 8 @8,7 z @8,5 b 8 0 4p b 8 1 4p 9 8 1 35 4p 4q \
      o 8 9 8 2 @8,5 7 8 10 1l 1m 35 4q @8,3 11 @8,7 12 @8,7 13 @8,7 14 @8,7 15 @8,7 16 @8,7 17 @8,7 18 @8,7 19 @8,5 b 9 0 4r b 9 1 4r 9 9 0 36 4r 4s \
      p 9 9 9 1 @8,7 2 @8,5 7 9 b 1n 1o 36 4s @8,3 1a @8,7 1b @8,7 f @8,7 1c @8,7 1d @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block133
