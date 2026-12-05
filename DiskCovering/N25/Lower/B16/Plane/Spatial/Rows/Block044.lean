module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block044

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block017.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block017.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨383,
    "1c 1 5 1 1w 0 9 k 3a 8 a 5 0 1q 1r 3a 4w -1 a 2 5 8 0 l 3b 2 5 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,3 8 b 6 1 1s 1t 3b 0 r b 8 b 7 @a,9 8 \
      @a,9 9 @a,9 a @a,7 1 6 0 e 0 c m 3c @8,3 l @8,7 m @8,7 r @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g \
      @8,7 1i @8,7 1n @8,7 1o @8,7 1v @8,6 1 d 0 b l @8,4 e @8,7 j @8,7 l @8,7 m @8,7 r @8,7 s @8,7 t @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1f \
      @8,7 1g @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block044
