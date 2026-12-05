module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block010
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block011
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block013
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block014
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block015
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block010
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block011
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block013
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block014
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block015

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block034

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block010.entry ++
  (List.finRange 12).map Scalars.Block011.entry ++
  (List.finRange 12).map Scalars.Block012.entry ++
  (List.finRange 12).map Scalars.Block013.entry ++
  (List.finRange 12).map Scalars.Block014.entry ++
  (List.finRange 12).map Scalars.Block015.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block010.checked j
  · rw [← hj]; exact Scalars.Block011.checked j
  · rw [← hj]; exact Scalars.Block012.checked j
  · rw [← hj]; exact Scalars.Block013.checked j
  · rw [← hj]; exact Scalars.Block014.checked j
  · rw [← hj]; exact Scalars.Block015.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨365,
    "1c b 3 0 40 9 3 0 33 40 41 -1 3 7 3 1a 1c 1d 33 41 @8,3 1b @8,6 4 1c 1e 1f 34 43 4 7 4 b @8,5 b 5 0 44 9 5 0 35 44 45 -1 5 7 5 d 1g 1h 35 45 @8,3 \
      1d @8,7 g @8,7 h @8,7 1e @8,7 1f @8,7 1g @8,6 6 1h 1i 1j 36 47 6 7 6 1i @8,7 1j @8,6 7 1k 1k 1l 37 49 7 7 7 1l @8,7 1m @8,6 8 1n 1m 1n 38 4b 8 7 \
      8 1o @8,7 1p @8,7 1q @8,5 b 9 0 4c b 9 1 4c 9 9 0 39 4c 4d -1 9 9 9 3 @8,5 7 9 q 1o 1p 39 4d @8,3 r @8,7 1r @8,7 1s @8,7 1t @8,7 1u @8,6 a 1v 1q \
      1r 3a 4f a 7 a 1w @8,7 1x @8,7 1y @8,5 b b 1 4g 9 b 3 3b 4g 4h -1 b 7 b t 1s 1t 3b 4h @8,3 1z @8,7 u @8,7 20 @8,6 c 21 1u 1v 3c 4j c 7 c 22 @8,7 \
      23 @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block034
