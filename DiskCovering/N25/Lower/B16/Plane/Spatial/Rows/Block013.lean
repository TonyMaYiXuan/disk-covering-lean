module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block006
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block006

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block013

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block001.entry ++
  (List.finRange 12).map Scalars.Block002.entry ++
  (List.finRange 12).map Scalars.Block003.entry ++
  (List.finRange 12).map Scalars.Block004.entry ++
  (List.finRange 12).map Scalars.Block005.entry ++
  (List.finRange 12).map Scalars.Block006.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block001.checked j
  · rw [← hj]; exact Scalars.Block002.checked j
  · rw [← hj]; exact Scalars.Block003.checked j
  · rw [← hj]; exact Scalars.Block004.checked j
  · rw [← hj]; exact Scalars.Block005.checked j
  · rw [← hj]; exact Scalars.Block006.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨377,
    "1c b 5 1 41 9 5 0 34 41 42 -1 5 9 5 3 @8,5 7 5 0 1h 1i 34 42 @8,3 2 @8,7 4 @8,6 6 18 1j 1k 35 44 6 7 6 19 @8,7 1a @8,6 7 1b 1l 1m 36 46 7 7 7 a \
      @8,6 8 c 1n 1o 37 0 8 b 9 0 49 9 9 0 38 49 4a -1 9 7 9 d 1p 1q 38 4a @8,3 e @8,7 1c @8,7 g @8,7 j @8,6 a 1d 1r 1s 39 4c a 7 a 1e @8,7 1f @8,7 1g \
      @8,7 1h @8,7 1i @8,6 b k 1t 1u 3a 4e b 7 b l @8,7 m @8,7 n @8,7 p @8,7 q @8,6 c 1j 1v 1w 3b 4g c 7 c 1k @8,7 1l @8,7 1m @8,7 1n @8,6 d s 1x 1y \
      3c 4i d 7 d 1o @8,7 1p @8,6 e 1q 1z 20 3d 4k e 7 e 1r @8,7 1s @8,7 1t @8,7 1u @8,7 1v @8,7 1w @8,6 f 1x 21 22 3e 4m f 7 f v @8,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block013
