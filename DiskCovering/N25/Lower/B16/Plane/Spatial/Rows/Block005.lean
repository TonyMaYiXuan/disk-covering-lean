module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block005

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry ++
  (List.finRange 12).map Scalars.Block001.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block000.checked j
  · rw [← hj]; exact Scalars.Block001.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨387,
    "1c 1 2 1 10 0 3 g 33 @8,3 16 @8,7 17 @8,7 18 @8,7 1e @8,7 1f @8,7 1l @8,7 1m @8,7 1n @8,7 1u @8,7 1v @8,7 22 @8,7 29 @8,7 2i @8,4 2 2 8 0 h 34 2 \
      2 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,3 8 5 b 1 1h 1i 34 0 -1 5 8 5 c @a,9 d @a,9 e @a,9 f @a,9 g @a,9 h @a,7 1 3 0 f 0 6 i 35 @8,3 k @8,7 l @8,7 \
      m @8,7 n @8,7 r @8,7 t @8,7 u @8,7 v @8,7 11 @8,7 12 @8,7 13 @8,7 19 @8,7 1a @8,7 1b @8,7 1g @8,7 1h @8,7 1j @8,7 1w @8,7 24 @8,7 2d @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block005
