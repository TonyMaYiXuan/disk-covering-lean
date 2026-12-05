module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block009

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨373,
    "1c 1 6 0 10 0 c l 3b @8,3 16 @8,7 17 @8,7 18 @8,7 1e @8,7 1f @8,7 1m @8,7 1n @8,7 1u @8,7 1v @8,7 22 @8,7 29 @8,7 2i @8,6 1 c 0 b k @8,4 d @8,7 e \
      @8,7 i @8,7 j @8,7 k @8,7 l @8,7 r @8,7 s @8,7 t @8,7 u @8,7 z @8,7 10 @8,7 12 @8,7 16 @8,7 17 @8,7 1f @8,7 1n @8,4 2 6 8 0 l 3c 2 6 g @6,5 o \
      @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,5 20 @6,5 2g @6,3 8 d 4 1 1x 1y 3c 0 -1 d 8 d 5 @a,9 6 @a,7 1 7 0 j 0 e m 3d @8,3 k @8,7 n @8,6 1 j 0 d l @8,4 \
      r @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block009
