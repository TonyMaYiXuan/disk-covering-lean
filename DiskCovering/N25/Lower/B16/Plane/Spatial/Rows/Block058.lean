module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block058

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block027.entry ++
  (List.finRange 12).map Scalars.Block028.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block027.checked j
  · rw [← hj]; exact Scalars.Block028.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨383,
    "1c 1 6 1 s 0 b l 3c @8,3 t @8,7 10 @8,7 11 @8,7 18 @8,7 19 @8,7 1g @8,4 8 c 5 1 1u 1v 3c 0 s c 8 c 6 @a,7 2 6 g 0 m 3d 2 6 o @6,5 w @6,5 14 @6,5 \
      1c @6,3 8 d 7 1 1w 1x 3d 0 t d 8 d 8 @a,9 9 @a,9 a @a,7 1 7 0 e 0 e n 3e @8,3 f @8,7 k @8,7 l @8,7 m @8,7 n @8,7 t @8,7 u @8,7 11 @8,6 1 l 0 d m \
      @8,4 m @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1g @8,7 1h @8,7 1o @8,7 1p @8,4 8 e b 1 1y 1z 3e 0 u e 2 7 8 0 \
      n 3f 2 7 g @6,5 o @6,5 w @6,3 8 f c 1 20 21 3f 0 v f"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block058
