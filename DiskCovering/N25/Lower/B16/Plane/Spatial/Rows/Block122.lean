module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block122

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block061.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨375,
    "1c 1 1 0 1j 0 2 g 2z @8,3 1n @8,7 1r @8,7 1z @8,7 27 @8,7 2f @8,7 2n @8,6 1 k 1 1 m 2z 2 1 g 0 g 30 2 1 o @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,5 1s \
      @6,5 20 @6,5 28 @6,3 8 3 6 1 1b 1c 30 0 j 3 8 3 7 @a,9 8 @a,9 9 @a,7 1 2 0 c 0 4 h 31 @8,3 d @8,7 e @8,7 j @8,7 k @8,7 l @8,7 r @8,7 s @8,7 t \
      @8,7 y @8,7 z @8,7 10 @8,7 11 @8,7 16 @8,7 17 @8,7 1f @8,6 1 j 0 3 g @8,4 k @8,7 q @8,7 r @8,7 s @8,7 y @8,7 z @8,7 10 @8,7 16 @8,7 17 @8,7 1e \
      @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block122
