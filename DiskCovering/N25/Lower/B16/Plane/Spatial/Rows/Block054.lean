module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block024

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block054

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block024.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block024.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨373,
    "1c 1 0 0 29 0 0 g 30 @8,3 2h @8,6 1 b 0 f n @8,4 c @8,7 d @8,7 i @8,7 j @8,7 k @8,7 q @8,7 r @8,7 s @8,7 z @8,4 8 0 5 1 16 17 30 0 g 0 2 0 w 0 g \
      31 2 0 14 @6,5 1c @6,5 1k @6,5 20 @6,5 28 @6,3 8 1 6 1 18 19 31 0 h 1 8 1 7 @a,7 1 1 0 1o 0 2 h 32 @8,3 1p @8,7 24 @8,6 1 1o 0 1 g @8,4 1p @8,7 \
      24 @8,4 2 1 w 0 h 33 2 1 14 @6,5 1c @6,5 1k @6,5 20 @6,5 28 @6,3 8 3 8 1 1c 1d 33 0 j 3 8 3 9 @a,9 a @a,7 1 2 0 b 0 4 i 34 @8,3 c @8,7 d @8,7 i \
      @8,7 j @8,7 k @8,7 q @8,7 r @8,7 s @8,7 z @8,6 1 y 0 3 h @8,4 15 @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block054
