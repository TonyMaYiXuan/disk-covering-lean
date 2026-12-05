module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block004

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block012

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry ++
  (List.finRange 12).map Scalars.Block003.entry ++
  (List.finRange 12).map Scalars.Block004.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block000.checked j
  · rw [← hj]; exact Scalars.Block003.checked j
  · rw [← hj]; exact Scalars.Block004.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨377,
    "1c 3 h 0 1 2 8 3h 3i 3 d 0 4 3 8 3j 3k 3 e @8,7 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 d 0 5 4 8 3l 3m 3 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 d \
      0 6 5 8 3n 3o 3 e @8,7 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 c 0 3 6 8 3p 3q 3 d @8,7 e @8,7 f @8,7 g @8,7 h @8,6 7 0 0 17 18 2z 0 0 7 1 k \
      19 1a 30 3u 1 7 1 8 @8,6 2 l 1b 1c 31 3w 2 7 2 m @8,7 n @8,7 o @8,7 p @8,5 b 3 0 3x 9 3 0 32 3x 3y -1 3 7 3 q 1d 1e 32 3y @8,3 r @8,7 9 @8,7 s \
      @8,7 t @8,7 a @8,6 4 u 1f 1g 33 40 4 7 4 v @8,5 b 5 0 41"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block012
