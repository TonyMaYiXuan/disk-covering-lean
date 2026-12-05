module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block123

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry ++
  (List.finRange 12).map Scalars.Block062.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block061.checked j
  · rw [← hj]; exact Scalars.Block062.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨387,
    "1c 1 2 1 1f 0 3 g 31 @8,3 1m @8,7 1n @8,7 1t @8,7 1u @8,7 21 @8,7 22 @8,7 29 @8,7 2a @8,7 2h @8,4 8 4 a 1 1d 1e 31 0 k 4 2 2 8 0 h 32 2 2 g @6,5 \
      o @6,5 w @6,5 14 @6,5 1c @6,3 8 5 b 1 1f 1g 32 0 -1 5 8 5 c @a,9 d @a,9 e @a,9 f @a,9 g @a,7 1 3 0 e 0 6 i 33 @8,3 f @8,7 k @8,7 l @8,7 m @8,7 n \
      @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1g @8,7 1h @8,7 1i @8,7 1j @8,7 1o @8,7 1w @8,7 1x @8,7 24 @8,6 1 e 0 5 h @8,4 \
      f @8,7 k @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block123
