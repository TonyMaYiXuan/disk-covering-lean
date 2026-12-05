module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block022

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block009.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨387,
    "1c 1 0 0 x 0 0 g 30 @8,3 z @8,7 10 @8,7 15 @8,7 16 @8,7 17 @8,7 1d @8,7 1e @8,7 1f @8,7 1l @8,7 1m @8,7 1t @8,7 20 @8,7 21 @8,7 22 @8,7 28 @8,7 \
      29 @8,7 2g @8,7 2h @8,7 2i @8,7 2o @8,7 2x @8,6 1 6 0 f n @8,4 b @8,7 c @8,7 d @8,7 e @8,7 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 q @8,7 r \
      @8,7 s @8,7 u @8,7 y @8,7 z @8,7 10 @8,7 12 @8,7 15 @8,7 16 @8,7 17 @8,7 1d @8,7 1e @8,7 1m @8,4 8 0 5 1 16 17 30 0 -1 0"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block022
