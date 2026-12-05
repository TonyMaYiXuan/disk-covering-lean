module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block038
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block039
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block040
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block038
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block039
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block040

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block071

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block035.entry ++
  (List.finRange 12).map Scalars.Block038.entry ++
  (List.finRange 12).map Scalars.Block039.entry ++
  (List.finRange 12).map Scalars.Block040.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block035.checked j
  · rw [← hj]; exact Scalars.Block038.checked j
  · rw [← hj]; exact Scalars.Block039.checked j
  · rw [← hj]; exact Scalars.Block040.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨357,
    "1c 9 6 2 36 4o 4p m 6 7 6 k 1i 1j 36 4p @8,3 l @8,7 m @8,5 b 7 1 4q 9 7 3 37 4q 4r n 7 9 7 2 @8,5 7 7 1 1k 1l 37 4r @8,3 n @8,7 o @8,7 p @8,5 b 8 \
      0 4s b 8 1 4s 9 8 1 38 4s 4t o 8 9 8 2 @8,5 7 8 q 1m 1n 38 4t @8,3 3 @8,7 4 @8,7 r @8,7 6 @8,5 b 9 1 4u 9 9 3 39 4u 4v p 9 9 9 2 @8,5 7 9 9 1o \
      1p 39 4v @8,3 a @8,7 s @8,7 t @8,7 u @8,7 v @8,7 w @8,5 b a 0 4w b a 1 4w 9 a 1 3a 4w 4x q a 9 a 2 @8,5 7 a x 1q 1r 3a 4x @8,3 y @8,7 z @8,7 10 \
      @8,7 11 @8,7 12 @8,5 b b 0 4y 9 b 0 3b 4y 4z r b 9 b 1 @8,5 7 b 13 1s 1t 3b 4z @8,3 14 @8,7 15 @8,7 16 @8,7 17 @8,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block071
