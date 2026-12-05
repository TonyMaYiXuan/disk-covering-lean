module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block052
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block055
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block056
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block057
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block052
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block055
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block056
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block057

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block114

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block052.entry ++
  (List.finRange 12).map Scalars.Block055.entry ++
  (List.finRange 12).map Scalars.Block056.entry ++
  (List.finRange 12).map Scalars.Block057.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block052.checked j
  · rw [← hj]; exact Scalars.Block055.checked j
  · rw [← hj]; exact Scalars.Block056.checked j
  · rw [← hj]; exact Scalars.Block057.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨369,
    "1c 7 3 h 1b 1c 30 4g 3 7 3 i @8,7 j @8,7 0 @8,7 1 @8,7 2 @8,7 k @8,5 b 4 0 4h 9 4 1 31 4h 4i k 4 7 4 l 1d 1e 31 4i @8,3 m @8,7 n @8,7 o @8,7 3 \
      @8,7 p @8,7 q @8,7 r @8,5 b 5 0 4j b 5 1 4j 9 5 0 32 4j 4k l 5 9 5 1 @8,7 2 @8,5 7 5 s 1f 1g 32 4k @8,3 t @8,7 u @8,7 v @8,7 5 @8,7 6 @8,7 7 \
      @8,6 6 w 1h 1i 33 4m 6 7 6 x @8,7 y @8,7 z @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,5 b 7 0 4n 9 7 0 34 4n 4o n 7 7 7 a 1j 1k 34 4o @8,3 b @8,7 14 \
      @8,7 15 @8,6 8 16 1l 1m 35 4q 8 7 8 17 @8,7 18 @8,7 19 @8,7 1a @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block114
