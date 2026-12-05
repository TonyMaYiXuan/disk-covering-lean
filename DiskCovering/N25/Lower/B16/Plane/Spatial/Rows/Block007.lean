module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block007

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block002.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block002.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨389,
    "1c 1 4 0 2c 0 8 j 37 1 4 1 f 0 7 i @8,4 j @8,7 m @8,7 n @8,7 r @8,7 t @8,7 u @8,7 v @8,7 11 @8,7 12 @8,7 13 @8,7 18 @8,7 19 @8,7 1a @8,7 1h @8,7 \
      1o @8,7 1p @8,7 1v @8,7 1w @8,7 23 @8,7 24 @8,7 2c @8,4 8 8 0 0 1n 1o 37 0 -1 8 2 4 8 0 j 38 2 4 g @6,5 o @6,5 w @6,5 14 @6,5 20 @6,3 8 9 1 1 1p \
      1q 38 0 -1 9 8 9 2 @a,9 3 @a,9 @3h,3 @a,7 5 @a,9 6 @a,9 7 @a,7 1 5 0 f 0 a k 39 @8,3 k @8,7 m @8,7 n @8,7 u @8,7 v @8,7 11 @8,7 12 @8,7 13 @8,7 \
      18 @8,7 19 @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block007
