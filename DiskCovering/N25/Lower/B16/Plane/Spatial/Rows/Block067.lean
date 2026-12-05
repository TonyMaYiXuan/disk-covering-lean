module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block067

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block035.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block035.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨387,
    "1c 1 4 0 10 0 8 k 38 @8,3 11 @8,7 18 @8,7 19 @8,6 1 s 0 7 j @8,4 t @8,7 10 @8,7 11 @8,7 18 @8,7 19 @8,4 8 8 3 1 1m 1n 38 0 o 8 8 8 4 @a,9 5 @a,9 \
      6 @a,7 2 4 g 0 k 39 2 4 o @6,5 w @6,5 14 @6,3 8 9 7 1 1o 1p 39 0 p 9 8 9 8 @a,9 9 @a,9 a @a,7 1 5 0 l 0 a l 3a @8,3 m @8,7 t @8,7 u @8,7 11 @8,7 \
      12 @8,7 19 @8,6 1 l 0 9 k @8,4 m @8,7 t @8,7 u @8,7 11 @8,7 12 @8,7 19 @8,4 2 5 g 0 l 3b 2 5 o @6,5 w @6,5 14 @6,3 8 b b 1 1s 1t 3b 0 r b 1 6 0 \
      s 0 c m 3c @8,3 t @8,7 10 @8,7 11 @8,7 18 @8,7 19 @8,6 1 l 0 b l 3c"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block067
