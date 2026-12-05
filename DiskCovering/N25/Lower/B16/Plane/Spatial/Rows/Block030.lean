module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block011
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block011
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block030

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block011.entry ++
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block011.checked j
  · rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨389,
    "1c 2 6 1s 0 m 3d 2 6 20 @6,5 28 @6,3 8 d 8 1 1w 1x 3d 0 -1 d 8 d 9 @a,9 a @a,9 b @a,9 c @a,7 1 7 0 f 0 e n 3e @8,3 k @8,7 l @8,7 m @8,7 n @8,7 t \
      @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1g @8,7 1p @8,6 1 e 0 d m @8,4 f @8,7 j @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u \
      @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,7 18 @8,7 19 @8,7 1a @8,7 1b @8,7 1g @8,7 1h @8,7 1i @8,7 1o @8,7 1r @8,7 1v @8,7 1w @8,7 23 @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block030
