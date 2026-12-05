module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block125

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block062.entry ++
  (List.finRange 12).map Scalars.Block063.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block062.checked j
  · rw [← hj]; exact Scalars.Block063.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨383,
    "1c 1 4 0 1o 0 8 j 35 @8,3 1w @8,6 1 e 0 7 i @8,4 f @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 \
      19 @8,7 1a @8,7 1b @8,7 1f @8,7 1g @8,7 1n @8,7 1o @8,7 1v @8,7 1w @8,7 24 @8,4 8 8 a 1 1l 1m 35 0 o 8 2 4 8 0 j 36 2 4 g @6,5 o @6,5 w @6,5 14 \
      @6,5 1c @6,5 1k @6,5 1s @6,3 8 9 b 1 1n 1o 36 0 p 9 8 9 c @a,9 d @a,9 e @a,9 f @a,9 g @a,7 1 5 0 f 0 a k 37 @8,3 k @8,7 l @8,7 m @8,7 n @8,7 t \
      @8,7 u @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block125
