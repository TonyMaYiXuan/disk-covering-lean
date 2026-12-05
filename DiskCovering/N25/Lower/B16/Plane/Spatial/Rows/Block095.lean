module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block047
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block048
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block049
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block050
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block047
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block048
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block049
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block050

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block095

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block043.entry ++
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block047.entry ++
  (List.finRange 12).map Scalars.Block048.entry ++
  (List.finRange 12).map Scalars.Block049.entry ++
  (List.finRange 12).map Scalars.Block050.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block043.checked j
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block047.checked j
  · rw [← hj]; exact Scalars.Block048.checked j
  · rw [← hj]; exact Scalars.Block049.checked j
  · rw [← hj]; exact Scalars.Block050.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨365,
    "1c 9 7 0 34 45 46 -1 7 9 7 3 @8,5 7 7 6 1j 1k 34 46 @8,3 x @8,7 y @8,7 z @8,7 10 @8,7 11 @8,7 12 @8,5 b 8 1 47 9 8 2 35 47 48 -1 8 7 8 13 1l 1m \
      35 48 @8,3 14 @8,7 15 @8,7 16 @8,5 b 9 0 49 b 9 1 49 9 9 0 36 49 4a -1 9 9 9 3 @8,5 7 9 9 1n 1o 36 4a @8,3 17 @8,7 18 @8,7 19 @8,7 1a @8,5 b a 1 \
      4b 9 a 2 37 4b 4c -1 a 7 a 1b 1p 1q 37 4c @8,3 1c @8,7 1d @8,7 1e @8,7 1f @8,7 1g @8,7 1h @8,5 b b 0 4d 9 b 0 38 4d 4e -1 b 7 b b 1r 1s 38 4e \
      @8,3 c @8,7 d @8,7 1i @8,7 1j @8,7 1k @8,7 1l @8,7 1m @8,7 e @8,7 1n @8,6 c 1o 1t 1u 39 4g c 7 c 1p @8,7 1q @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block095
