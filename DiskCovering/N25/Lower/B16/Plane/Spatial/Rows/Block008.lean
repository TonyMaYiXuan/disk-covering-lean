module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block008

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block002.entry ++
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block002.checked j
  · rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨389,
    "1c 1 5 0 1a 0 a k 39 @8,3 1g @8,7 1h @8,7 1q @8,6 1 f 0 9 j @8,4 k @8,7 l @8,7 m @8,7 n @8,7 r @8,7 t @8,7 u @8,7 v @8,7 11 @8,7 12 @8,7 13 @8,7 \
      19 @8,7 1a @8,7 1b @8,7 1g @8,7 1h @8,7 1j @8,7 1w @8,7 24 @8,7 2d @8,4 2 5 8 0 k 3a 2 5 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,3 8 b 8 1 1t 1u 3a 0 \
      -1 b 8 b 9 @a,9 a @a,9 b @a,9 c @a,9 d @a,9 e @a,9 f @a,7 1 6 0 c 0 c l 3b @8,3 i @8,7 j @8,7 k @8,7 q @8,7 r @8,7 s @8,7 y @8,7 z @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block008
