module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block057

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block026.entry ++
  (List.finRange 12).map Scalars.Block027.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block026.checked j
  · rw [← hj]; exact Scalars.Block027.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨393,
    "1c 1 5 0 s 0 a l 3a @8,3 t @8,7 u @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1g @8,6 1 m 0 9 k @8,4 s @8,7 t @8,7 u @8,7 11 @8,7 12 @8,7 18 @8,7 19 \
      @8,7 1g @8,4 8 a 8 0 1q 1r 3a 4w -1 a 2 5 g 0 l 3b 2 5 o @6,5 w @6,5 14 @6,5 1c @6,3 8 b 9 1 1s 1t 3b 0 r b 8 b a @a,9 b @a,9 c @a,9 d @a,9 e \
      @a,9 f @a,9 g @a,7 1 6 0 l 0 c m 3c @8,3 m @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 17 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g @8,7 1n @8,7 1o \
      @8,6 1 l 0 b l @8,4 m @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block057
