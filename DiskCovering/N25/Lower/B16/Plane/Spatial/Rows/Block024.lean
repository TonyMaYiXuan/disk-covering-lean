module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block010
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block010

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block024

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block010.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block010.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨391,
    "1c 1 2 1 10 0 3 h 34 @8,3 15 @8,7 16 @8,7 17 @8,7 1d @8,7 1e @8,7 1f @8,7 1l @8,7 1m @8,7 1t @8,7 20 @8,7 21 @8,7 22 @8,7 28 @8,7 29 @8,7 2g @8,7 \
      2h @8,7 2i @8,7 2o @8,7 2x @8,4 8 4 a 1 1e 1f 34 0 -1 4 8 4 b @a,9 c @a,7 2 2 8 0 i 35 2 2 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,3 8 5 d 1 1g 1h 35 \
      0 -1 5 8 5 e @a,9 f @a,9 g @a,9 h @a,9 i @a,7 1 3 0 e 0 6 j 36 @8,3 f @8,7 j @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 13 \
      @8,7 18 @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block024
