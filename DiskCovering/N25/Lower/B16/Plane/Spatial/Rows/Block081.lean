module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block081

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

private def itemsPayload : CompactData.Payload := ⟨365,
    "1c 4 1 0 9 -2kt5b 2z60w tro8v 1njchs 2v 2w 17 18 1 0 1 1 0 f m 2x @8,3 2 @8,7 6 @8,7 9 @8,7 a @8,7 b @8,7 d @8,7 e @8,7 i @8,7 j @8,7 k @8,7 l \
      @8,7 q @8,7 r @8,7 s @8,7 y @8,7 z @8,7 15 @8,7 16 @8,7 1e @8,4 8 0 7 1 15 16 2x 0 -1 0 2 0 8 1 m 2y 2 0 o @6,3 1 1 0 h 0 2 g 2z @8,3 i @8,7 13 \
      @8,7 1b @8,7 1j @8,7 1r @8,7 1z @8,7 27 @8,7 2f @8,7 2n @8,7 2v @8,6 1 a 1 1 m @8,4 i @8,4 2 1 8 0 g 30 2 1 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,5 \
      1k @6,5 1s @6,5 20 @6,5 28 @6,5 2g @6,3"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block081
