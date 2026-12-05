module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block082

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block042.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block042.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨389,
    "1c 2 1 2o 0 g 30 8 3 8 1 1b 1c 30 0 -1 3 8 3 9 @a,9 a @a,7 1 2 0 6 0 4 h 31 @8,3 7 @8,7 a @8,7 c @8,7 d @8,7 e @8,7 f @8,7 i @8,7 j @8,7 k @8,7 l \
      @8,7 m @8,7 q @8,7 r @8,7 s @8,7 t @8,7 z @8,7 10 @8,7 11 @8,7 13 @8,7 16 @8,7 17 @8,7 18 @8,7 1f @8,7 1i @8,7 1m @8,7 1n @8,7 1u @8,7 21 @8,7 \
      22 @8,7 2a @8,6 1 c 0 3 g @8,4 d @8,7 e @8,7 i @8,7 j @8,7 k @8,7 l @8,7 q @8,7 r @8,7 s @8,7 t @8,7 y @8,7 z @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block082
